/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.ThreeSum.SubsetConv.ErrorBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Analysis.SpecialFunctions.RationalExpLog
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Log

/-!
# Explicit parameters and Corollary 2.4 exponent bounds for §2.2 subset-convolution 3SUM

Explicit computable parameter selection (`paramT`, `paramS`, `paramD`, `paramTrials`,
`paramRounds`) and asymptotic entropy-exponent analysis for [ChanItakuraMaYu2026], Corollary 2.4
(§2.2, p. 9; a step toward Corollary 2.4 tracked in #4667).

With `γ = 1/5` (`paramT P = ⌊log₂(P) / 10⌋`),
`δ = 33/1000` (`paramS P = min (2 * paramT P) ⌊367 * log₂(P) / 2000⌋`),
`paramD P U = max 2 (paramT P + ⌈⌈log₂(240 * P * max 1 (log₂(3 * U)))⌉ / 2⌉)`,
`paramTrials d t = 16 * 2^(2 * d) / (C(d, 2t) * C(2t, t)) + 1`, and
`paramRounds N M = Nat.clog 2 (N * M)` (where `P = |A| * |B| = n̂^2`, `N = |A| + |B|`, `M = |C|`),
this module proves:

1. **Exact error probability `≤ 1 / N`** (with zero false positives) for `amplified` on every
   nonempty instance with `Bdd U A`, `Bdd U B`, `Bdd U C` (`prob_error_amplified_param_le`).
2. **Corollary 2.4 expected-work exponent bound** (`exists_corollary24_work_bound`): for any
   polynomial universe degree `κ`, there exist constants `P₀` and `K` depending only on `κ` such
   that for all nonempty `A, B, C` with `|A| * |B| ≥ P₀`, `U ≤ N^κ`, and `|C| ≤ N^κ`, the total
   expected bad-bucket pair work plus `TrimmedYates.program` convolution instruction budget across
   all `R` rounds is at most
   `K * (n̂ ^ (1965 / 1000) + N * n̂ ^ (899 / 1000) + |C| * n̂ ^ (965 / 1000))`
   where `n̂ = √(|A| * |B|)`.
3. **Balanced 3SUM specialization** (`exists_corollary24_balanced_bound`): when
   `|A| = |B| = |C| = n` and `U ≤ (2 * n)^κ`, the expected work bound is `O_κ(n ^ (1965 / 1000))`
   (strictly subquadratic with exponent saving `0.035 > 0`, without matrix multiplication).

Because the outer prime-sampling and bad-bucket loop is not yet compiled into a standalone
randomized Word-RAM `Program` (tracked in #4667), these theorems are presented as an explicit step
toward Corollary 2.4 rather than as a complete Word-RAM running-time theorem.

## Main definitions

* `Cslib.Algorithms.ThreeSum.SubsetConv.paramT`, `paramS`, `paramD`, `paramTrials`,
  `paramRounds`: explicit computable parameter functions for Corollary 2.4.
* `Cslib.Algorithms.ThreeSum.SubsetConv.expectedTotalWork`: `R` times the per-round expected
  bad-bucket pair work and six-call `TrimmedYates.program` instruction budget.

## Main results

* `Cslib.Algorithms.ThreeSum.SubsetConv.prob_error_amplified_param_le`: simultaneous error
  probability `≤ 1 / N` for all `c ∈ C` with zero false positives.
* `Cslib.Algorithms.ThreeSum.SubsetConv.exists_corollary24_work_bound`: explicit Corollary 2.4
  asymptotic work bound `O_κ(n̂^1.965 + N * n̂^0.899 + |C| * n̂^0.965)`.
* `Cslib.Algorithms.ThreeSum.SubsetConv.exists_corollary24_balanced_bound`: balanced
  `O_κ(n^1.965)` bound for `|A| = |B| = |C| = n`.

## References

* [T. M. Chan, R. Itakura, Z. Ma, Y. Yu, *3SUM Made Simpler (Without Matrix Multiplication),
  k-SUM Hypothesis Refuted for Odd k, and Real 3SUM/APSP Derandomized*][ChanItakuraMaYu2026],
  §2.2, Corollary 2.4, p. 9.
-/

public section

namespace Cslib.Algorithms.ThreeSum.SubsetConv

open Finset Real Cslib.Algorithms.ThreeSum Cslib.Algorithms.WordRAM.TrimmedYates

/-! ### Explicit computable parameters for Corollary 2.4 -/

/-- Hamming-weight parameter `t = ⌊log₂(P) / 10⌋ ≈ 0.2 * log₂ n̂` for `P = |A| * |B|`. -/
@[expose] def paramT (P : ℕ) : ℕ :=
  Nat.log 2 P / 10

/-- Trimming threshold `s = min (2 * paramT P) ⌊367 * log₂(P) / 2000⌋ ≈ 0.367 * log₂ n̂` for
`P = |A| * |B|`, capped at `2 * paramT P` so `s ≤ 2 * t` holds unconditionally for all `P`. -/
@[expose] def paramS (P : ℕ) : ℕ :=
  min (2 * paramT P) (367 * Nat.log 2 P / 2000)

/-- Auxiliary prime-window offset `e = ⌈⌈log₂(240 * P * max 1 (log₂(3 * U)))⌉ / 2⌉`. -/
@[expose] def paramOffset (P U : ℕ) : ℕ :=
  (Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) + 1) / 2

/-- Universe bit-length `d = max 2 (paramT P + paramOffset P U)`. -/
@[expose] def paramD (P U : ℕ) : ℕ :=
  max 2 (paramT P + paramOffset P U)

/-- Inner trial count `μ = ⌊16 * 2^(2 * d) / (C(d, 2t) * C(2t, t))⌋ + 1`. -/
@[expose] def paramTrials (d t : ℕ) : ℕ :=
  16 * 2 ^ (2 * d) / (d.choose (2 * t) * (2 * t).choose t) + 1

/-- Outer round count `R = ⌈log₂(N * M)⌉` for error probability `≤ 1 / N` across `M = |C|`
queries. -/
@[expose] def paramRounds (N M : ℕ) : ℕ :=
  Nat.clog 2 (N * M)

theorem two_le_paramD (P U : ℕ) : 2 ≤ paramD P U :=
  le_max_left 2 _

theorem paramS_le_two_mul_paramT (P : ℕ) : paramS P ≤ 2 * paramT P :=
  Nat.min_le_left _ _

theorem two_mul_paramT_le_paramD {P U : ℕ} (hP : 1 ≤ P) : 2 * paramT P ≤ paramD P U := by
  have hL : 2 ^ Nat.log 2 P ≤ P := Nat.pow_log_le_self 2 (by omega)
  have h1 : 2 ^ Nat.log 2 P ≤ 240 * P * max 1 (Nat.log 2 (3 * U)) := by
    have hmax : 1 ≤ max 1 (Nat.log 2 (3 * U)) := le_max_left 1 _
    calc
      2 ^ Nat.log 2 P ≤ P := hL
      _ ≤ 240 * P := by omega
      _ ≤ 240 * P * max 1 (Nat.log 2 (3 * U)) := Nat.le_mul_of_pos_right _ hmax
  have hclog : Nat.log 2 P ≤ Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) :=
    (Nat.clog_pow 2 (Nat.log 2 P) Nat.one_lt_two).symm.trans_le (Nat.clog_mono_right 2 h1)
  have hoff : Nat.log 2 P / 2 ≤ paramOffset P U := by
    unfold paramOffset
    omega
  have ht : paramT P ≤ paramOffset P U := by
    unfold paramT
    omega
  exact (show 2 * paramT P ≤ paramT P + paramOffset P U by omega).trans (le_max_right 2 _)

/-- `paramD P U` unconditionally satisfies the `K = 10` Markov good-prime condition for
`P = |A| * |B|`. -/
theorem paramD_markov_cond (P U : ℕ) :
    120 * (paramD P U + 1) * P * (2 * paramT P).choose (paramT P) * Nat.log 2 (3 * U) ≤
      paramD P U * 2 ^ (2 * paramD P U) := by
  set t := paramT P
  set e := paramOffset P U
  set d := paramD P U
  have hd2 : 2 ≤ d := two_le_paramD P U
  have hte : t + e ≤ d := le_max_right 2 _
  have h2e_ge : Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) ≤ 2 * e := by
    unfold e paramOffset
    omega
  have hpow_e : 240 * P * Nat.log 2 (3 * U) ≤ 2 ^ (2 * e) := by
    calc
      240 * P * Nat.log 2 (3 * U)
          ≤ 240 * P * max 1 (Nat.log 2 (3 * U)) := Nat.mul_le_mul_left _ (le_max_right 1 _)
      _ ≤ 2 ^ Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) := Nat.le_pow_clog Nat.one_lt_two _
      _ ≤ 2 ^ (2 * e) := Nat.pow_le_pow_right Nat.two_pos h2e_ge
  have hch : (2 * t).choose t ≤ 2 ^ (2 * t) := Nat.choose_le_two_pow (2 * t) t
  have hd1 : d + 1 ≤ 2 * d := by omega
  calc
    120 * (d + 1) * P * (2 * t).choose t * Nat.log 2 (3 * U)
        ≤ 120 * (2 * d) * P * 2 ^ (2 * t) * Nat.log 2 (3 * U) := by
          gcongr
    _ = d * (2 ^ (2 * t) * (240 * P * Nat.log 2 (3 * U))) := by ring
    _ ≤ d * (2 ^ (2 * t) * 2 ^ (2 * e)) := by gcongr
    _ = d * 2 ^ (2 * (t + e)) := by rw [← pow_add]; ring_nf
    _ ≤ d * 2 ^ (2 * d) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right Nat.two_pos (by omega))

/-- `paramTrials d t` guarantees `exp (-μ * singleTrialProb d t) ≤ 1 / 10` whenever `2 * t ≤ d`. -/
theorem paramTrials_exp_le {d t : ℕ} (h2t : 2 * t ≤ d) :
    Real.exp (-(paramTrials d t : ℝ) * singleTrialProb d t) ≤ 1 / 10 := by
  have hpos_ch : 0 < d.choose (2 * t) * (2 * t).choose t :=
    Nat.mul_pos (Nat.choose_pos h2t) (Nat.choose_pos (by omega))
  have hdiv : 16 * 2 ^ (2 * d) < paramTrials d t * (d.choose (2 * t) * (2 * t).choose t) := by
    unfold paramTrials
    conv_rhs => rw [Nat.add_one_mul]
    exact Nat.lt_div_mul_add hpos_ch
  have h3 : (3 : ℝ) ≤ (paramTrials d t : ℝ) * singleTrialProb d t := by
    unfold singleTrialProb
    have hpow : ((2 ^ (d + 1) : ℕ) : ℝ) ^ 2 = 4 * ((2 ^ (2 * d) : ℕ) : ℝ) := by
      push_cast
      rw [pow_succ, two_mul, pow_add]
      ring
    rw [hpow]
    have hdivR : (16 : ℝ) * ((2 ^ (2 * d) : ℕ) : ℝ) ≤
        (paramTrials d t : ℝ) * ((d.choose (2 * t) * (2 * t).choose t : ℕ) : ℝ) := by
      exact_mod_cast hdiv.le
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  have hexp3 : (10 : ℝ) ≤ Real.exp 3 := by
    have h1 : (25 / 10 : ℝ) ≤ Real.exp 1 := by
      have := Real.expLower_le_exp 4 (x := (1 : ℚ)) (by decide)
      norm_num [Real.expLower, Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have hpow : (25 / 10 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h1 3
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow ⊢
    linarith
  calc
    Real.exp (-(paramTrials d t : ℝ) * singleTrialProb d t)
        ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
    _ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp3
    _ = 1 / 10 := by norm_num

/-- **Error-probability theorem for Corollary 2.4 parameters** ([ChanItakuraMaYu2026], Corollary
2.4, p. 9): with `t = paramT P`, `d = paramD P U`, `μ = paramTrials d t`, and
`R = paramRounds N |C|`, `amplified` has zero false positives and simultaneous error probability at
most `1 / N` across all queries `c ∈ C`. -/
theorem prob_error_amplified_param_le {U : ℕ} {A B C : Finset ℤ}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA : Bdd U A) (hB : Bdd U B) (hC : Bdd U C) :
    let P := #A * #B
    let N := #A + #B
    let t := paramT P
    let d := paramD P U
    let μ := paramTrials d t
    let R := paramRounds N #C
    ((amplified d t μ (two_le_paramD P U) A B C R).toOuterMeasure
        {S | S ≠ C.filter fun c => ∃ a ∈ A, ∃ b ∈ B, a + b = c}).toReal ≤
      1 / (N : ℝ) := by
  intro P N t d μ R
  have hP : 1 ≤ P := Nat.mul_pos (Finset.card_pos.mpr hA_ne) (Finset.card_pos.mpr hB_ne)
  have hN : 1 ≤ N := by
    have := Finset.card_pos.mpr hA_ne
    omega
  have herr := prob_error_amplified_le (R := R) (two_le_paramD P U) hA hB hC
    (paramD_markov_cond P U) (paramTrials_exp_le (two_mul_paramT_le_paramD hP))
  have h5 : (2 : ℝ) ^ R ≤ (5 : ℝ) ^ R := pow_le_pow_left₀ (by norm_num) (by norm_num) R
  have hclog : (N : ℝ) * (#C : ℝ) ≤ (2 : ℝ) ^ R := by
    exact_mod_cast Nat.le_pow_clog Nat.one_lt_two (N * #C)
  have h5pos : (0 : ℝ) < (5 : ℝ) ^ R := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine herr.trans ?_
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h5pos, one_div]
  have hmul : (N : ℝ) * (#C : ℝ) ≤ (5 : ℝ) ^ R := hclog.trans h5
  rw [← mul_le_mul_iff_right₀ hNpos]
  calc
    (N : ℝ) * (#C : ℝ) ≤ (5 : ℝ) ^ R := hmul
    _ = (N : ℝ) * ((N : ℝ)⁻¹ * (5 : ℝ) ^ R) := by field_simp [hNpos.ne']

/-! ### Certified numerical binary-entropy bounds -/

private theorem le_log_of_expTaylorUpper {N m : ℕ} (hN : 0 < N) {x y : ℚ}
    (h0 : 0 ≤ y) (h1 : y ≤ 1) (hx : Real.expTaylorUpper N m y ≤ x) :
    ((m * y : ℚ) : ℝ) ≤ Real.log x := by
  have he : Real.exp ((m : ℝ) * (y : ℝ)) ≤ (x : ℝ) :=
    (Real.exp_le_expTaylorUpper hN m h0 h1).trans (by exact_mod_cast hx)
  have hxpos : (0 : ℝ) < (x : ℝ) := (Real.exp_pos _).trans_le he
  rw [← Real.exp_le_exp, Real.exp_log hxpos]
  simpa [Rat.cast_mul, Rat.cast_natCast] using he

private theorem log_le_of_expLower_pow {N m : ℕ} {x y : ℚ}
    (hy : 0 ≤ y) (hxpos : 0 < x) (hx : x ≤ Real.expLower N y ^ m) :
    Real.log x ≤ ((m * y : ℚ) : ℝ) := by
  have he : (x : ℝ) ≤ Real.exp ((m : ℝ) * (y : ℝ)) :=
    (by exact_mod_cast hx : (x : ℝ) ≤ ((Real.expLower N y ^ m : ℚ) : ℝ)).trans
      (Real.expLower_pow_le_exp N m hy)
  rw [← Real.exp_le_exp, Real.exp_log (by exact_mod_cast hxpos)]
  simpa [Rat.cast_mul, Rat.cast_natCast] using he

private theorem binEntropy_eq_mul_log_inv (p : ℝ) :
    Real.binEntropy p = p * Real.log p⁻¹ + (1 - p) * Real.log (1 - p)⁻¹ := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, Real.log_inv,
    Real.log_inv]
  ring

private theorem binEntropy_ge_of_expTaylorUpper {N₁ m₁ N₂ m₂ : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) {p y₁ y₂ : ℚ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hy₁0 : 0 ≤ y₁) (hy₁1 : y₁ ≤ 1) (hy₂0 : 0 ≤ y₂) (hy₂1 : y₂ ≤ 1)
    (hx₁ : Real.expTaylorUpper N₁ m₁ y₁ ≤ p⁻¹) (hx₂ : Real.expTaylorUpper N₂ m₂ y₂ ≤ (1 - p)⁻¹) :
    ((p * (m₁ * y₁) + (1 - p) * (m₂ * y₂) : ℚ) : ℝ) ≤ Real.binEntropy (p : ℝ) := by
  have hl₁ := le_log_of_expTaylorUpper hN₁ hy₁0 hy₁1 hx₁
  have hl₂ := le_log_of_expTaylorUpper hN₂ hy₂0 hy₂1 hx₂
  rw [binEntropy_eq_mul_log_inv]
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0.le
  have h1pR : (0 : ℝ) ≤ 1 - (p : ℝ) := by
    have : (p : ℝ) < 1 := by exact_mod_cast hp1
    linarith
  push_cast at hl₁ hl₂ ⊢
  nlinarith

private theorem binEntropy_le_of_expLower_pow {N₁ m₁ N₂ m₂ : ℕ} {p y₁ y₂ : ℚ}
    (hp0 : 0 < p) (hp1 : p < 1) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hx₁ : p⁻¹ ≤ Real.expLower N₁ y₁ ^ m₁) (hx₂ : (1 - p)⁻¹ ≤ Real.expLower N₂ y₂ ^ m₂) :
    Real.binEntropy (p : ℝ) ≤ ((p * (m₁ * y₁) + (1 - p) * (m₂ * y₂) : ℚ) : ℝ) := by
  have hu₁ := log_le_of_expLower_pow hy₁ (inv_pos.mpr hp0) hx₁
  have hu₂ := log_le_of_expLower_pow hy₂ (inv_pos.mpr (sub_pos.mpr hp1)) hx₂
  rw [binEntropy_eq_mul_log_inv]
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0.le
  have h1pR : (0 : ℝ) ≤ 1 - (p : ℝ) := by
    have : (p : ℝ) < 1 := by exact_mod_cast hp1
    linarith
  push_cast at hu₁ hu₂ ⊢
  nlinarith

private theorem binEntropy_3331_ge :
    (91805 / 100000 : ℝ) * Real.log 2 ≤ Real.binEntropy (3331 / 10000) := by
  have h := binEntropy_ge_of_expTaylorUpper (N₁ := 8) (m₁ := 2) (N₂ := 8) (m₂ := 1)
    (by decide) (by decide) (p := 3331 / 10000) (y₁ := 109931 / 200000) (y₂ := 40511 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Real.expTaylorUpper, Real.expLower, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Real.expTaylorUpper, Real.expLower, Finset.sum_range_succ, Nat.factorial])
  norm_num at h
  linarith [Real.log_two_lt_d9]

private theorem binEntropy_3059_le :
    Real.binEntropy (3059 / 10000) ≤ (88840 / 100000 : ℝ) * Real.log 2 := by
  have h := binEntropy_le_of_expLower_pow (N₁ := 10) (m₁ := 2) (N₂ := 8) (m₂ := 1)
    (p := 3059 / 10000) (y₁ := 118450 / 200000) (y₂ := 36515 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Real.expLower, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Real.expLower, Finset.sum_range_succ, Nat.factorial])
  norm_num at h
  linarith [Real.log_two_gt_d9]

private theorem binEntropy_828_le :
    Real.binEntropy (828 / 10000) ≤ (4120 / 10000 : ℝ) * Real.log 2 := by
  have h := binEntropy_le_of_expLower_pow (N₁ := 10) (m₁ := 4) (N₂ := 6) (m₂ := 1)
    (p := 828 / 10000) (y₁ := 24914 / 40000) (y₂ := 8644 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Real.expLower, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Real.expLower, Finset.sum_range_succ, Nat.factorial])
  norm_num at h
  linarith [Real.log_two_gt_d9]

private theorem paramT_bounds (P : ℕ) :
    (Nat.log 2 P : ℝ) / 10 - 1 ≤ (paramT P : ℝ) ∧ (paramT P : ℝ) ≤ (Nat.log 2 P : ℝ) / 10 := by
  set L := Nat.log 2 P
  constructor
  · have hnat : L < (paramT P + 1) * 10 := by
      rw [Nat.add_one_mul]; exact Nat.lt_div_mul_add (by decide)
    have hreal : (L : ℝ) < ((paramT P : ℝ) + 1) * 10 := by exact_mod_cast hnat
    linarith
  · have hnat : paramT P * 10 ≤ L := Nat.div_mul_le_self L 10
    have hreal : (paramT P : ℝ) * 10 ≤ (L : ℝ) := by exact_mod_cast hnat
    linarith

private theorem two_rpow_tenth_le_two_mul_pow_paramT (P : ℕ) :
    (2 : ℝ) ^ ((1 / 10 : ℝ) * (Nat.log 2 P : ℝ)) ≤ 2 * ((2 ^ paramT P : ℕ) : ℝ) := by
  have hL_le : Nat.log 2 P ≤ 10 * paramT P + 9 := by unfold paramT; omega
  have hL_leR : (Nat.log 2 P : ℝ) ≤ 10 * (paramT P : ℝ) + 9 := by exact_mod_cast hL_le
  have h1 : (2 : ℝ) ^ ((1 / 10 : ℝ) * (Nat.log 2 P : ℝ)) ≤ (2 : ℝ) ^ ((paramT P : ℝ) + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one] at h1
  simpa [mul_comm] using h1

private theorem paramD_eq_add_of_window {P U : ℕ} (hL40 : 40000 ≤ Nat.log 2 P)
    (hd_lo : (5999 / 10000 : ℝ) * (Nat.log 2 P : ℝ) ≤ (paramD P U : ℝ)) :
    paramD P U = paramT P + paramOffset P U :=
  max_eq_right (by
    by_contra hlt
    have hd2 : paramD P U = 2 := max_eq_left (by omega)
    rw [hd2] at hd_lo
    have h40 : (40000 : ℝ) ≤ (Nat.log 2 P : ℝ) := by exact_mod_cast hL40
    norm_num at hd_lo
    linarith)

/-! ### Elementary combinatorial and polynomial-vs-exponential helpers -/

/-- `4^t ≤ (2t + 1) * C(2t, t)` since the middle binomial coefficient dominates all `2t + 1`
terms of `(1 + 1)^(2t)`. -/
private theorem four_pow_le_mul_centralBinom (t : ℕ) :
    4 ^ t ≤ (2 * t + 1) * (2 * t).choose t := by
  calc
    4 ^ t = 2 ^ (2 * t) := by rw [pow_mul]; norm_num
    _ = ∑ k ∈ Finset.range (2 * t + 1), (2 * t).choose k := (Nat.sum_range_choose (2 * t)).symm
    _ ≤ ∑ _k ∈ Finset.range (2 * t + 1), (2 * t).choose t :=
          Finset.sum_le_sum fun k _ => by simpa using Nat.choose_le_middle k (2 * t)
    _ = (2 * t + 1) * (2 * t).choose t := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Any `x^m` is absorbed into `C * 2^(c * x)` for every `c > 0` and `x ≥ 0`. -/
private theorem pow_le_const_mul_two_rpow {m : ℕ} {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → x ^ m ≤ K * (2 : ℝ) ^ (c * x) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha : 0 < c * Real.log 2 := mul_pos hc hlog2
  refine ⟨(m.factorial : ℝ) / (c * Real.log 2) ^ m, by positivity, fun x hx => ?_⟩
  have hexp : (c * Real.log 2 * x) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * Real.log 2 * x) :=
    Real.pow_div_factorial_le_exp _ (by positivity) m
  have hrpow : Real.exp (c * Real.log 2 * x) = (2 : ℝ) ^ (c * x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  rw [hrpow, mul_pow, div_le_iff₀ (by positivity)] at hexp
  have hpow_pos : 0 < (c * Real.log 2) ^ m := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpow_pos]
  nlinarith

/-- For every `κ`, `paramD P U` lies in `[0.5999 L, 0.6001 L]` and `log₂(3U) ≤ (κ + 2) L` once
`L = log₂ P` is sufficiently large. -/
theorem exists_paramD_window (κ : ℕ) :
    ∃ L₀ : ℕ, 40000 ≤ L₀ ∧ κ + 2 ≤ L₀ ∧
      ∀ {P U N : ℕ}, 1 ≤ P → N ≤ P + 1 → U ≤ N ^ κ → L₀ ≤ Nat.log 2 P →
        let L := Nat.log 2 P
        ((5999 / 10000 : ℝ) * L ≤ (paramD P U : ℝ) ∧
          (paramD P U : ℝ) ≤ (6001 / 10000 : ℝ) * L) ∧
        (Nat.log 2 (3 * U) : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) := by
  obtain ⟨K₂, hK₂pos, hK₂⟩ := pow_le_const_mul_two_rpow (m := 1) (c := 1 / 20000) (by norm_num)
  let B := Nat.ceil (480 * ((κ + 2 : ℕ) : ℝ) * K₂) + 1
  let L₀ := max 40000 (max (κ + 2) (20000 * (Nat.clog 2 B + 10)))
  refine ⟨L₀, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    fun {P U N} hP hNP hUN hL₀ => ?_⟩
  set L := Nat.log 2 P
  have hL40 : 40000 ≤ L := (le_max_left _ _).trans hL₀
  have hLκ : κ + 2 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL₀
  have hP_lt : P < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two P
  have hP_ge : 2 ^ L ≤ P := Nat.pow_log_le_self 2 (by omega)
  have hN_lt : N ≤ 2 ^ (L + 1) := by omega
  have h3U : 3 * U ≤ 2 ^ (κ * (L + 1) + 2) := by
    calc
      3 * U ≤ 3 * N ^ κ := Nat.mul_le_mul_left 3 hUN
      _ ≤ 4 * (2 ^ (L + 1)) ^ κ := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hN_lt κ)
      _ = 2 ^ 2 * 2 ^ ((L + 1) * κ) := by
            rw [← pow_mul]
            norm_num
      _ = 2 ^ (κ * (L + 1) + 2) := by
            rw [← pow_add]
            ring_nf
  have hlogU_nat : Nat.log 2 (3 * U) ≤ κ * (L + 1) + 2 :=
    (Nat.log_mono_right h3U).trans_eq (Nat.log_pow Nat.one_lt_two _)
  have hlogU_le : Nat.log 2 (3 * U) ≤ (κ + 2) * L :=
    hlogU_nat.trans (by nlinarith)
  have hmaxU : max 1 (Nat.log 2 (3 * U)) ≤ (κ + 2) * L :=
    max_le (by nlinarith) hlogU_le
  have hlin :
      480 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ≤ (B : ℝ) * (2 : ℝ) ^ ((1 / 20000 : ℝ) * L) := by
    have h1 := hK₂ (L : ℝ) (Nat.cast_nonneg L)
    rw [pow_one] at h1
    have hB : 480 * ((κ + 2 : ℕ) : ℝ) * K₂ ≤ (B : ℝ) := by
      have hc : 480 * ((κ + 2 : ℕ) : ℝ) * K₂ ≤ (Nat.ceil (480 * ((κ + 2 : ℕ) : ℝ) * K₂) : ℝ) :=
        Nat.le_ceil _
      have hs : (Nat.ceil (480 * ((κ + 2 : ℕ) : ℝ) * K₂) : ℝ) ≤ (B : ℝ) :=
        Nat.cast_le.mpr (Nat.le_succ _)
      exact hc.trans hs
    calc
      480 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ)
          ≤ 480 * ((κ + 2 : ℕ) : ℝ) * (K₂ * (2 : ℝ) ^ ((1 / 20000 : ℝ) * L)) := by gcongr
      _ = (480 * ((κ + 2 : ℕ) : ℝ) * K₂) * (2 : ℝ) ^ ((1 / 20000 : ℝ) * L) := by ring
      _ ≤ (B : ℝ) * (2 : ℝ) ^ ((1 / 20000 : ℝ) * L) := by gcongr
  have hBpow : (B : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 B : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.le_pow_clog Nat.one_lt_two B
  have hexp_shift : (Nat.clog 2 B : ℝ) + (1 / 20000 : ℝ) * L ≤ ((L / 10000 - 2 : ℕ) : ℝ) := by
    have hLbig : 20000 * (Nat.clog 2 B + 10) ≤ L :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hL₀
    have hdiv : 2 * (Nat.clog 2 B + 10) ≤ L / 10000 := by omega
    have hdivR : ((L / 10000 - 2 : ℕ) : ℝ) = (L / 10000 : ℕ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hdiv_ge : (L : ℝ) / 10000 - 1 ≤ ((L / 10000 : ℕ) : ℝ) := by
      have hnat : L < (L / 10000 + 1) * 10000 := by
        rw [Nat.add_one_mul]
        exact Nat.lt_div_mul_add (by decide)
      have hreal : (L : ℝ) < (((L / 10000 : ℕ) : ℝ) + 1) * 10000 := by exact_mod_cast hnat
      linarith
    have hc_le : (Nat.clog 2 B : ℝ) + 10 ≤ (L : ℝ) / 20000 := by
      have hreal : 20000 * ((Nat.clog 2 B : ℝ) + 10) ≤ (L : ℝ) := by exact_mod_cast hLbig
      linarith
    linarith
  have h480_pow : 480 * (κ + 2) * L ≤ 2 ^ (L / 10000 - 2) := by
    have hR : 480 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ≤ ((2 ^ (L / 10000 - 2) : ℕ) : ℝ) := by
      calc
        480 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ)
            ≤ (B : ℝ) * (2 : ℝ) ^ ((1 / 20000 : ℝ) * L) := hlin
        _ ≤ (2 : ℝ) ^ (Nat.clog 2 B : ℝ) * (2 : ℝ) ^ ((1 / 20000 : ℝ) * L) := by gcongr
        _ = (2 : ℝ) ^ ((Nat.clog 2 B : ℝ) + (1 / 20000 : ℝ) * L) :=
              (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ ≤ (2 : ℝ) ^ (((L / 10000 - 2 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_shift
        _ = ((2 ^ (L / 10000 - 2) : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
              push_cast
              rfl
    exact_mod_cast hR
  have hprod_le : 240 * P * max 1 (Nat.log 2 (3 * U)) ≤ 2 ^ (L + (L / 10000 - 2)) := by
    calc
      240 * P * max 1 (Nat.log 2 (3 * U))
          ≤ 240 * (2 ^ (L + 1)) * ((κ + 2) * L) := by gcongr
      _ = 2 ^ L * (480 * (κ + 2) * L) := by
            rw [pow_succ]
            ring
      _ ≤ 2 ^ L * 2 ^ (L / 10000 - 2) := Nat.mul_le_mul_left _ h480_pow
      _ = 2 ^ (L + (L / 10000 - 2)) := (pow_add 2 _ _).symm
  have hclog_le : Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) ≤ L + (L / 10000 - 2) :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hprod_le
  have hclog_ge : L ≤ Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) := by
    have hmax1 : 1 ≤ max 1 (Nat.log 2 (3 * U)) := le_max_left 1 _
    have hpow : 2 ^ L ≤ 240 * P * max 1 (Nat.log 2 (3 * U)) :=
      hP_ge.trans (by nlinarith)
    exact (Nat.clog_pow 2 L Nat.one_lt_two).symm.trans_le (Nat.clog_mono_right 2 hpow)
  have hoff_ge : L / 2 ≤ paramOffset P U := by
    unfold paramOffset
    omega
  have hoff_le : paramOffset P U ≤ L / 2 + L / 20000 := by
    unfold paramOffset
    omega
  have hd_eq : paramD P U = paramT P + paramOffset P U := max_eq_right (by
    unfold paramT
    omega)
  have hd_ge_nat : L / 10 + L / 2 ≤ paramD P U := by
    rw [hd_eq]
    unfold paramT
    omega
  have hd_le_nat : paramD P U ≤ L / 10 + L / 2 + L / 20000 := by
    rw [hd_eq]
    unfold paramT
    omega
  refine ⟨⟨?_, ?_⟩, by exact_mod_cast hlogU_le⟩
  · have hnat : 5999 * L ≤ 10000 * paramD P U := by omega
    have hreal : 5999 * (L : ℝ) ≤ 10000 * (paramD P U : ℝ) := by exact_mod_cast hnat
    linarith
  · have hnat : 10000 * paramD P U ≤ 6001 * L := by omega
    have hreal : 10000 * (paramD P U : ℝ) ≤ 6001 * (L : ℝ) := by exact_mod_cast hnat
    linarith

/-- Lower bound `2^(0.550738 L) ≤ (d + 1) * C(d, 2t)` in the Corollary 2.4 parameter window. -/
private theorem choose_paramD_ge {P d : ℕ} (hL40 : 40000 ≤ Nat.log 2 P)
    (h2t_d : 2 * paramT P ≤ d)
    (hd_lo : (5999 / 10000 : ℝ) * (Nat.log 2 P : ℝ) ≤ (d : ℝ))
    (hd_hi : (d : ℝ) ≤ (6001 / 10000 : ℝ) * (Nat.log 2 P : ℝ)) :
    (2 : ℝ) ^ ((550738 / 1000000 : ℝ) * (Nat.log 2 P : ℝ)) ≤
      ((d + 1 : ℕ) : ℝ) * (d.choose (2 * paramT P) : ℝ) := by
  set L := Nat.log 2 P
  set t := paramT P
  have hL40R : (40000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL40
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  obtain ⟨ht_lo, ht_hi⟩ := paramT_bounds P
  have hratio_lo : (3331 / 10000 : ℝ) ≤ ((2 * t : ℕ) : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]; push_cast; nlinarith
  have hratio_hi : ((2 * t : ℕ) : ℝ) / (d : ℝ) ≤ 2⁻¹ := by
    rw [div_le_iff₀ hd_pos]; push_cast; linarith
  have hmono : Real.binEntropy (3331 / 10000) ≤ Real.binEntropy (((2 * t : ℕ) : ℝ) / (d : ℝ)) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩
      ⟨by positivity, hratio_hi⟩ hratio_lo
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp_le : (550738 / 1000000 : ℝ) * (L : ℝ) * Real.log 2 ≤
      (d : ℝ) * Real.binEntropy (((2 * t : ℕ) : ℝ) / (d : ℝ)) := by
    have h1 : (91805 / 100000 : ℝ) * Real.log 2 ≤ Real.binEntropy (((2 * t : ℕ) : ℝ) / (d : ℝ)) :=
      binEntropy_3331_ge.trans hmono
    calc
      (550738 / 1000000 : ℝ) * (L : ℝ) * Real.log 2
          ≤ (5999 / 10000 : ℝ) * (L : ℝ) * ((91805 / 100000 : ℝ) * Real.log 2) := by nlinarith
      _ ≤ (d : ℝ) * Real.binEntropy (((2 * t : ℕ) : ℝ) / (d : ℝ)) := by gcongr
  have h2pow : (2 : ℝ) ^ ((550738 / 1000000 : ℝ) * (L : ℝ)) =
      Real.exp ((550738 / 1000000 : ℝ) * (L : ℝ) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2pow]
  exact (Real.exp_le_exp.mpr hexp_le).trans
    (by simpa [Nat.cast_add, Nat.cast_one] using Cslib.exp_mul_binEntropy_le_succ_mul_choose h2t_d)

/-- Upper bound `lowCount d (paramS P) ≤ 2^(0.533129 L)` in the Corollary 2.4 parameter window. -/
theorem lowCount_paramD_le {P d : ℕ}
    (hd_lo : (5999 / 10000 : ℝ) * (Nat.log 2 P : ℝ) ≤ (d : ℝ))
    (hd_hi : (d : ℝ) ≤ (6001 / 10000 : ℝ) * (Nat.log 2 P : ℝ)) :
    (lowCount d (paramS P) : ℝ) ≤ (2 : ℝ) ^ ((533129 / 1000000 : ℝ) * (Nat.log 2 P : ℝ)) := by
  set L := Nat.log 2 P
  set s := paramS P
  have hs_hi : (s : ℝ) ≤ (367 / 2000 : ℝ) * (L : ℝ) := by
    have hs_div : s ≤ 367 * L / 2000 := Nat.min_le_right _ _
    have hnat : s * 2000 ≤ 367 * L :=
      (Nat.mul_le_mul_right 2000 hs_div).trans (Nat.div_mul_le_self (367 * L) 2000)
    have hreal : (s : ℝ) * 2000 ≤ 367 * (L : ℝ) := by exact_mod_cast hnat
    linarith
  have hs_le : (s : ℝ) ≤ (3059 / 10000 : ℝ) * (d : ℝ) := by nlinarith
  have hent := Cslib.sum_choose_le_exp_mul_binEntropy (n := d) (r := s) (α := 3059 / 10000)
    (by norm_num) (by norm_num) hs_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h0 : 0 ≤ Real.binEntropy (3059 / 10000) :=
    Real.binEntropy_nonneg (by norm_num) (by norm_num)
  have hexp_le : (d : ℝ) * Real.binEntropy (3059 / 10000) ≤
      (533129 / 1000000 : ℝ) * (L : ℝ) * Real.log 2 := by
    calc
      (d : ℝ) * Real.binEntropy (3059 / 10000)
          ≤ (6001 / 10000 : ℝ) * (L : ℝ) * ((88840 / 100000 : ℝ) * Real.log 2) :=
            mul_le_mul hd_hi binEntropy_3059_le h0 (by positivity)
      _ ≤ (533129 / 1000000 : ℝ) * (L : ℝ) * Real.log 2 := by nlinarith
  have h2pow : (2 : ℝ) ^ ((533129 / 1000000 : ℝ) * (L : ℝ)) =
      Real.exp ((533129 / 1000000 : ℝ) * (L : ℝ) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2pow, lowCount, Nat.cast_sum]
  exact hent.trans (Real.exp_le_exp.mpr hexp_le)

/-- Upper bound `highCount (2 * paramT P) (paramS P) ≤ 2^(0.0824 L)` for `40000 ≤ log₂ P`. -/
theorem highCount_paramT_le {P : ℕ} (hL40 : 40000 ≤ Nat.log 2 P) :
    (highCount (2 * paramT P) (paramS P) : ℝ) ≤
      (2 : ℝ) ^ ((824 / 10000 : ℝ) * (Nat.log 2 P : ℝ)) := by
  set L := Nat.log 2 P
  set t := paramT P
  set s := paramS P
  have hs_2t : s ≤ 2 * t := paramS_le_two_mul_paramT P
  rw [← sum_range_sub_eq_highCount hs_2t, Nat.cast_sum]
  have hL40R : (40000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL40
  obtain ⟨ht_lo, ht_hi⟩ := paramT_bounds P
  have hs_lo : (367 / 2000 : ℝ) * (L : ℝ) - 1 ≤ (s : ℝ) := by
    have hs_eq : s = 367 * L / 2000 := min_eq_right (by unfold paramT; omega)
    have hnat : 367 * L < (s + 1) * 2000 := by
      rw [hs_eq]
      omega
    have hreal : 367 * (L : ℝ) < ((s : ℝ) + 1) * 2000 := by exact_mod_cast hnat
    linarith
  have hsub_le : ((2 * t - s : ℕ) : ℝ) ≤ (828 / 10000 : ℝ) * ((2 * t : ℕ) : ℝ) := by
    rw [Nat.cast_sub hs_2t]; push_cast; nlinarith
  have hent := Cslib.sum_choose_le_exp_mul_binEntropy (n := 2 * t) (r := 2 * t - s)
    (α := 828 / 10000) (by norm_num) (by norm_num) hsub_le
  have h0 : 0 ≤ Real.binEntropy (828 / 10000) :=
    Real.binEntropy_nonneg (by norm_num) (by norm_num)
  have h2t_le : ((2 * t : ℕ) : ℝ) ≤ (2 / 10 : ℝ) * (L : ℝ) := by push_cast; linarith
  have hexp_le : ((2 * t : ℕ) : ℝ) * Real.binEntropy (828 / 10000) ≤
      (824 / 10000 : ℝ) * (L : ℝ) * Real.log 2 := by
    calc
      ((2 * t : ℕ) : ℝ) * Real.binEntropy (828 / 10000)
          ≤ (2 / 10 : ℝ) * (L : ℝ) * ((4120 / 10000 : ℝ) * Real.log 2) :=
            mul_le_mul h2t_le binEntropy_828_le h0 (by positivity)
      _ = (824 / 10000 : ℝ) * (L : ℝ) * Real.log 2 := by ring
  have h2pow : (2 : ℝ) ^ ((824 / 10000 : ℝ) * (L : ℝ)) =
      Real.exp ((824 / 10000 : ℝ) * (L : ℝ) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2pow]
  exact hent.trans (Real.exp_le_exp.mpr hexp_le)

/-- Bounds on `2^(2 * paramOffset P U)` relative to `P * max 1 (log₂(3U))`. -/
private theorem two_pow_two_mul_paramOffset_bounds {P U : ℕ} (hP : 1 ≤ P) :
    240 * (P : ℝ) * (max 1 (Nat.log 2 (3 * U)) : ℝ) ≤ ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ) ∧
    ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ) ≤ 960 * (P : ℝ) * (max 1 (Nat.log 2 (3 * U)) : ℝ) := by
  constructor
  · have h1 : Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) ≤ 2 * paramOffset P U := by
      unfold paramOffset; omega
    exact_mod_cast (Nat.le_pow_clog Nat.one_lt_two _).trans (Nat.pow_le_pow_right Nat.two_pos h1)
  · have hpos : 2 ≤ 240 * P * max 1 (Nat.log 2 (3 * U)) := by
      have : 1 ≤ max 1 (Nat.log 2 (3 * U)) := le_max_left 1 _
      nlinarith
    have hlt := Nat.pow_pred_clog_lt_self 2
      (by omega : 1 < 240 * P * max 1 (Nat.log 2 (3 * U)))
    have h2e_le : 2 * paramOffset P U ≤
        Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) - 1 + 2 := by
      unfold paramOffset; omega
    have hnat : 2 ^ (2 * paramOffset P U) ≤ 960 * P * max 1 (Nat.log 2 (3 * U)) := by
      calc
        2 ^ (2 * paramOffset P U)
            ≤ 2 ^ (Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) - 1 + 2) :=
              Nat.pow_le_pow_right Nat.two_pos h2e_le
        _ = 4 * 2 ^ (Nat.clog 2 (240 * P * max 1 (Nat.log 2 (3 * U))) - 1) := by
              rw [pow_add]; norm_num; ring
        _ ≤ 4 * (240 * P * max 1 (Nat.log 2 (3 * U))) := Nat.mul_le_mul_left 4 hlt.le
        _ = 960 * P * max 1 (Nat.log 2 (3 * U)) := by ring
    exact_mod_cast hnat

/-- Shared upper bound `2^(2 * paramOffset P U) ≤ 1920 * (κ + 2) * L * 2^L` and the exact
rational relaxation of `paramTrials d t` in the Corollary 2.4 parameter window. -/
private theorem paramOffset_two_pow_and_trials_div {P U κ : ℕ} (hP : 1 ≤ P)
    (hL40 : 40000 ≤ Nat.log 2 P)
    (hlogU : (Nat.log 2 (3 * U) : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (Nat.log 2 P : ℝ)) :
    let L := Nat.log 2 P
    let t := paramT P
    let d := paramD P U
    ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ) ≤
      1920 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ (L : ℝ) ∧
    (paramTrials d t : ℝ) ≤
      16 * ((2 ^ (2 * d) : ℕ) : ℝ) / ((d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ)) + 1 := by
  intro L t d
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hκ1 : (1 : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ κ + 2)
  have h2t_d : 2 * t ≤ d := two_mul_paramT_le_paramD hP
  constructor
  · have hP_le : (P : ℝ) ≤ 2 * (2 : ℝ) ^ (L : ℝ) := by
      rw [Real.rpow_natCast]
      have hlt := (Nat.lt_pow_succ_log_self Nat.one_lt_two P).le
      rw [pow_succ'] at hlt
      exact_mod_cast hlt
    have hL_U_le : (max 1 (Nat.log 2 (3 * U)) : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) :=
      max_le (by nlinarith) hlogU
    obtain ⟨_, h2e_hi⟩ := two_pow_two_mul_paramOffset_bounds (U := U) hP
    calc
      ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ)
          ≤ 960 * (P : ℝ) * (max 1 (Nat.log 2 (3 * U)) : ℝ) := h2e_hi
      _ ≤ 960 * (2 * (2 : ℝ) ^ (L : ℝ)) * (((κ + 2 : ℕ) : ℝ) * (L : ℝ)) := by gcongr
      _ = 1920 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ (L : ℝ) := by ring
  · have hch_pos : (0 : ℝ) < (d.choose (2 * t) : ℝ) := by exact_mod_cast Nat.choose_pos h2t_d
    have hcb_pos : (0 : ℝ) < ((2 * t).choose t : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ 2 * t)
    unfold paramTrials
    rw [Nat.cast_add, Nat.cast_one]
    have hR : ((16 * 2 ^ (2 * d) / (d.choose (2 * t) * (2 * t).choose t) : ℕ) : ℝ) *
        ((d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ)) ≤ 16 * ((2 ^ (2 * d) : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (16 * 2 ^ (2 * d)) (d.choose (2 * t) * (2 * t).choose t)
    have hle := (le_div_iff₀ (mul_pos hch_pos hcb_pos)).mpr hR
    linarith

private theorem two_pow_two_mul_paramT_le {P : ℕ} (hL40 : 40000 ≤ Nat.log 2 P) :
    ((2 ^ (2 * paramT P) : ℕ) : ℝ) ≤
      (Nat.log 2 P : ℝ) * ((2 * paramT P).choose (paramT P) : ℝ) := by
  have h4 : ((2 ^ (2 * paramT P) : ℕ) : ℝ) ≤
      ((2 * paramT P + 1 : ℕ) : ℝ) * ((2 * paramT P).choose (paramT P) : ℝ) := by
    have h := four_pow_le_mul_centralBinom (paramT P)
    have h4eq : 4 ^ paramT P = 2 ^ (2 * paramT P) := by
      rw [pow_mul]
      norm_num
    rw [h4eq] at h
    exact_mod_cast h
  have h2t1 : ((2 * paramT P + 1 : ℕ) : ℝ) ≤ (Nat.log 2 P : ℝ) := by
    have hnat : 2 * paramT P + 1 ≤ Nat.log 2 P := by
      unfold paramT
      omega
    exact_mod_cast hnat
  exact h4.trans (mul_le_mul_of_nonneg_right h2t1 (Nat.cast_nonneg _))

/-- Upper bound on the inner trial count `paramTrials (paramD P U) (paramT P)` in the
Corollary 2.4 parameter window: `μ ≤ 30721 * (κ + 2) * L^3 * 2^(0.449262 * L)`. -/
theorem paramTrials_le_of_window {P U κ : ℕ} (hP : 1 ≤ P) (hL40 : 40000 ≤ Nat.log 2 P)
    (hd_lo : (5999 / 10000 : ℝ) * (Nat.log 2 P : ℝ) ≤ (paramD P U : ℝ))
    (hd_hi : (paramD P U : ℝ) ≤ (6001 / 10000 : ℝ) * (Nat.log 2 P : ℝ))
    (hlogU : (Nat.log 2 (3 * U) : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (Nat.log 2 P : ℝ)) :
    let L := Nat.log 2 P
    (paramTrials (paramD P U) (paramT P) : ℝ) ≤
      30721 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 3 *
        (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) := by
  intro L
  set t := paramT P
  set d := paramD P U
  have h2t_d : 2 * t ≤ d := two_mul_paramT_le_paramD hP
  have hL40R : (40000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL40
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
  have hκ1 : (1 : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ κ + 2)
  have hd_eq : d = t + paramOffset P U := paramD_eq_add_of_window hL40 hd_lo
  obtain ⟨hP_2e, hdiv⟩ := paramOffset_two_pow_and_trials_div hP hL40 hlogU
  have h4t := two_pow_two_mul_paramT_le hL40
  have hch_pos : (0 : ℝ) < (d.choose (2 * t) : ℝ) := by exact_mod_cast Nat.choose_pos h2t_d
  have hcb_pos : (0 : ℝ) < ((2 * t).choose t : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : t ≤ 2 * t)
  have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
    push_cast
    linarith [hd_hi]
  have hchoose_lb := choose_paramD_ge hL40 h2t_d hd_lo hd_hi
  have h2d2 : ((2 ^ (2 * d) : ℕ) : ℝ) =
      ((2 ^ (2 * t) : ℕ) : ℝ) * ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ) := by
    rw [hd_eq, mul_add, pow_add]
    push_cast
    rfl
  have h2L_split : (2 : ℝ) ^ (L : ℝ) ≤
      (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) * (L : ℝ) * (d.choose (2 * t) : ℝ) := by
    have hsp : (2 : ℝ) ^ (L : ℝ) =
        (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) *
        (2 : ℝ) ^ ((550738 / 1000000 : ℝ) * (L : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    calc
      (2 : ℝ) ^ (L : ℝ)
          = (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) *
              (2 : ℝ) ^ ((550738 / 1000000 : ℝ) * (L : ℝ)) := hsp
      _ ≤ (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) *
            (((d + 1 : ℕ) : ℝ) * (d.choose (2 * t) : ℝ)) := by gcongr
      _ ≤ (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) * ((L : ℝ) * (d.choose (2 * t) : ℝ)) := by
            gcongr
      _ = (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) * (L : ℝ) * (d.choose (2 * t) : ℝ) := by
            ring
  have hfrac :
      16 * ((2 ^ (2 * d) : ℕ) : ℝ) / ((d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ)) ≤
        30720 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 3 *
          (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) := by
    rw [div_le_iff₀ (mul_pos hch_pos hcb_pos), h2d2]
    calc
      16 * (((2 ^ (2 * t) : ℕ) : ℝ) * ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ))
          ≤ 16 * (((L : ℝ) * ((2 * t).choose t : ℝ)) *
              (1920 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ (L : ℝ))) := by gcongr
      _ ≤ 16 * (((L : ℝ) * ((2 * t).choose t : ℝ)) *
              (1920 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) *
                ((2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) * (L : ℝ) *
                  (d.choose (2 * t) : ℝ)))) := by gcongr
      _ = 30720 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 3 *
            (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) *
            ((d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ)) := by ring
  have hone : (1 : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 3 *
      (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    calc
      (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) := by
            gcongr
  linarith

/-- Upper bound on the query-side coefficient `paramTrials d t * C(d, 2t) / 2^d` in the
Corollary 2.4 parameter window: `μ * C(d, 2t) / 2^d ≤ 1985 * (κ + 2) * L^2 * 2^(0.4 * L)`. -/
theorem paramTrials_mul_queryRatio_le_of_window {P U κ : ℕ} (hP : 1 ≤ P)
    (hL40 : 40000 ≤ Nat.log 2 P)
    (hd_lo : (5999 / 10000 : ℝ) * (Nat.log 2 P : ℝ) ≤ (paramD P U : ℝ))
    (hlogU : (Nat.log 2 (3 * U) : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (Nat.log 2 P : ℝ)) :
    let L := Nat.log 2 P
    let t := paramT P
    let d := paramD P U
    (paramTrials d t : ℝ) * ((d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ)) ≤
      1985 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) := by
  intro L t d
  have h2t_d : 2 * t ≤ d := two_mul_paramT_le_paramD hP
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hκ1 : (1 : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ κ + 2)
  have hd_eq : d = t + paramOffset P U := paramD_eq_add_of_window hL40 hd_lo
  obtain ⟨hP_2e, hdiv⟩ := paramOffset_two_pow_and_trials_div hP hL40 hlogU
  have h4t := two_pow_two_mul_paramT_le hL40
  have hch_pos : (0 : ℝ) < (d.choose (2 * t) : ℝ) := by exact_mod_cast Nat.choose_pos h2t_d
  have hcb_pos : (0 : ℝ) < ((2 * t).choose t : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : t ≤ 2 * t)
  have h2d_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
  have h2t_lb := two_rpow_tenth_le_two_mul_pow_paramT P
  have h2e_ub : ((2 ^ paramOffset P U : ℕ) : ℝ) ≤
      44 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ)) := by
    have hsq : ((2 ^ paramOffset P U : ℕ) : ℝ) ^ 2 ≤
        (44 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ))) ^ 2 := by
      have hsqL :
          ((2 ^ paramOffset P U : ℕ) : ℝ) ^ 2 = ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ) := by
        rw [two_mul, pow_add]
        push_cast
        ring
      have hsq2 : ((2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ))) ^ 2 = (2 : ℝ) ^ (L : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      rw [hsqL, mul_pow, mul_pow, mul_pow, hsq2]
      have h1 : (1 : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) := by gcongr
      have hsq_kl : ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
        nlinarith
      calc
        ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ)
            ≤ 1920 * (((κ + 2 : ℕ) : ℝ) * (L : ℝ)) * (2 : ℝ) ^ (L : ℝ) := by linarith [hP_2e]
        _ ≤ 44 ^ 2 * (((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 2) * (2 : ℝ) ^ (L : ℝ) := by
              gcongr
              norm_num
        _ = 44 ^ 2 * ((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 2 * (2 : ℝ) ^ (L : ℝ) := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hterm1 :
      (16 * ((2 ^ (2 * d) : ℕ) : ℝ) / ((d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ))) *
        ((d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ)) ≤
        1408 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) := by
    have hsimp :
        (16 * ((2 ^ (2 * d) : ℕ) : ℝ) / ((d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ))) *
          ((d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ)) =
        16 * ((2 ^ d : ℕ) : ℝ) / ((2 * t).choose t : ℝ) := by
      have h2d_sq : ((2 ^ (2 * d) : ℕ) : ℝ) = ((2 ^ d : ℕ) : ℝ) ^ 2 := by
        rw [two_mul, pow_add]
        push_cast
        ring
      rw [h2d_sq]
      field_simp [hch_pos.ne', hcb_pos.ne', h2d_pos.ne']
    rw [hsimp, div_le_iff₀ hcb_pos]
    have h2d_fac : ((2 ^ d : ℕ) : ℝ) = ((2 ^ t : ℕ) : ℝ) * ((2 ^ paramOffset P U : ℕ) : ℝ) := by
      rw [hd_eq, pow_add]
      push_cast
      rfl
    have h2t_sq : ((2 ^ (2 * t) : ℕ) : ℝ) = ((2 ^ t : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ) := by
      rw [two_mul, pow_add]
      push_cast
      rfl
    have hsplit : (2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ)) =
        (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) * (2 : ℝ) ^ ((1 / 10 : ℝ) * (L : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
    refine le_of_mul_le_mul_right ?_ hLpos
    calc
      16 * ((2 ^ d : ℕ) : ℝ) * (L : ℝ)
          = 16 * ((2 ^ t : ℕ) : ℝ) * ((2 ^ paramOffset P U : ℕ) : ℝ) * (L : ℝ) := by
            rw [h2d_fac]
            ring
      _ ≤ 16 * ((2 ^ t : ℕ) : ℝ) *
            (44 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ))) *
            (L : ℝ) := by gcongr
      _ = 704 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) *
            ((2 ^ t : ℕ) : ℝ) * (2 : ℝ) ^ ((1 / 10 : ℝ) * (L : ℝ)) := by
            rw [hsplit]
            ring
      _ ≤ 704 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) *
            ((2 ^ t : ℕ) : ℝ) * (2 * ((2 ^ t : ℕ) : ℝ)) := by gcongr
      _ = 1408 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) *
            ((2 ^ (2 * t) : ℕ) : ℝ) := by
            rw [h2t_sq]
            ring
      _ ≤ 1408 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) *
            ((L : ℝ) * ((2 * t).choose t : ℝ)) := by gcongr
      _ = 1408 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) *
            ((2 * t).choose t : ℝ) * (L : ℝ) := by ring
  have hterm2 : (d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h2d_pos]
    exact_mod_cast Nat.choose_le_two_pow d (2 * t)
  have hone : (1 : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    calc
      (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) := by gcongr
  calc
    (paramTrials d t : ℝ) * ((d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ))
        ≤ (16 * ((2 ^ (2 * d) : ℕ) : ℝ) / ((d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ)) + 1) *
            ((d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ)) := by gcongr
    _ = (16 * ((2 ^ (2 * d) : ℕ) : ℝ) / ((d.choose (2 * t) : ℝ) * ((2 * t).choose t : ℝ))) *
          ((d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ)) +
          (d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ) := by ring
    _ ≤ 1408 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) + 1 := by
          linarith
    _ ≤ 1985 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) := by
          linarith

/-! ### Total expected work and Corollary 2.4 exponent theorem -/

/-- Total expected work across `R` independent rounds: `R` times the per-round expected bad-bucket
pair work and six-call `TrimmedYates.program` instruction budget from `expectedRoundWork_le`. -/
@[expose] noncomputable def expectedTotalWork (d t s μ R : ℕ)
    (A B C : Finset ℤ) : ℝ :=
  (R : ℝ) *
    ((∑ p : {p // p ∈ primeWindow d},
        letI : NeZero p.val := ⟨(prime_of_mem_primeWindow p.property).ne_zero⟩
        (roundBadWork p.val A B : ℝ) +
          (μ : ℝ) * ((∑ h : HashParams p.val, (trialConvWork p.val d t s h A B C : ℝ)) /
            (Fintype.card (HashParams p.val) : ℝ))) / (#(primeWindow d) : ℝ))

/-- Upper bound on the bad-bucket pair work factor `P / 2^(paramD P U)` in the Corollary 2.4
parameter window: `P / 2^d ≤ 4 * 2^(0.4 * log₂ P)`. -/
theorem prod_div_two_pow_paramD_le {P U : ℕ} (hP : 1 ≤ P) (hL40 : 40000 ≤ Nat.log 2 P)
    (hd_lo : (5999 / 10000 : ℝ) * (Nat.log 2 P : ℝ) ≤ (paramD P U : ℝ)) :
    (P : ℝ) / (2 ^ paramD P U : ℝ) ≤ 4 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (Nat.log 2 P : ℝ)) := by
  set L := Nat.log 2 P
  set t := paramT P
  set d := paramD P U
  set nHat := Real.sqrt (P : ℝ)
  have hnHat_pos : 0 < nHat := Real.sqrt_pos.mpr (by exact_mod_cast hP)
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have hd_eq : d = t + paramOffset P U := paramD_eq_add_of_window hL40 hd_lo
  obtain ⟨h2e_lo, _⟩ := two_pow_two_mul_paramOffset_bounds (U := U) hP
  have h2e_ge_nHat : nHat ≤ ((2 ^ paramOffset P U : ℕ) : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hm : (1 : ℝ) ≤ (max 1 (Nat.log 2 (3 * U)) : ℝ) := by exact_mod_cast le_max_left 1 _
    have hsq : ((2 ^ (2 * paramOffset P U) : ℕ) : ℝ) = ((2 ^ paramOffset P U : ℕ) : ℝ) ^ 2 := by
      rw [two_mul, pow_add]
      push_cast
      ring
    have hP_le_prod : (P : ℝ) ≤ 240 * (P : ℝ) * (max 1 (Nat.log 2 (3 * U)) : ℝ) := by nlinarith
    linarith
  have hnHat_ub : nHat ≤ 2 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hP_le : (P : ℝ) ≤ 2 * (2 : ℝ) ^ (L : ℝ) := by
      rw [Real.rpow_natCast]
      have hlt := (Nat.lt_pow_succ_log_self Nat.one_lt_two P).le
      rw [pow_succ'] at hlt
      exact_mod_cast hlt
    have hsq2 : ((2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ))) ^ 2 = (2 : ℝ) ^ (L : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    have hsq : (2 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ))) ^ 2 = 4 * (2 : ℝ) ^ (L : ℝ) := by
      rw [mul_pow, hsq2]
      norm_num
    linarith
  have h2t_lb := two_rpow_tenth_le_two_mul_pow_paramT P
  rw [div_le_iff₀ h2d_pos]
  have h2d_fac : (2 ^ d : ℝ) = ((2 ^ t : ℕ) : ℝ) * ((2 ^ paramOffset P U : ℕ) : ℝ) := by
    rw [hd_eq, pow_add]
    push_cast
    rfl
  have hP_sq : (P : ℝ) = nHat * nHat := (Real.mul_self_sqrt (Nat.cast_nonneg P)).symm
  have hsplit : (2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ)) =
      (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) * (2 : ℝ) ^ ((1 / 10 : ℝ) * (L : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [h2d_fac, hP_sq]
  calc
    nHat * nHat
        ≤ (2 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (L : ℝ))) * ((2 ^ paramOffset P U : ℕ) : ℝ) :=
          mul_le_mul hnHat_ub h2e_ge_nHat hnHat_pos.le (by positivity)
    _ = 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) * (2 : ℝ) ^ ((1 / 10 : ℝ) * (L : ℝ)) *
          ((2 ^ paramOffset P U : ℕ) : ℝ) := by
          rw [hsplit]
          ring
    _ ≤ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) * (2 * ((2 ^ t : ℕ) : ℝ)) *
          ((2 ^ paramOffset P U : ℕ) : ℝ) := by gcongr
    _ = 4 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) *
          (((2 ^ t : ℕ) : ℝ) * ((2 ^ paramOffset P U : ℕ) : ℝ)) := by ring

/-- Upper bound on the outer round count `paramRounds N M` when `N ≤ P + 1`, `M ≤ N^κ`, and
`κ + 2 ≤ log₂ P`. -/
theorem paramRounds_le_of_window {P N M κ : ℕ} (hNP : N ≤ P + 1) (hM : M ≤ N ^ κ)
    (hLκ : κ + 2 ≤ Nat.log 2 P) :
    (paramRounds N M : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (Nat.log 2 P : ℝ) := by
  set L := Nat.log 2 P
  have hN_le : N ≤ 2 ^ (L + 1) := by
    have hlt : P < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two P
    omega
  have hNM : N * M ≤ 2 ^ ((κ + 1) * (L + 1)) := by
    calc
      N * M ≤ N * N ^ κ := Nat.mul_le_mul_left N hM
      _ = N ^ (κ + 1) := (pow_succ' N κ).symm
      _ ≤ (2 ^ (L + 1)) ^ (κ + 1) := Nat.pow_le_pow_left hN_le (κ + 1)
      _ = 2 ^ ((κ + 1) * (L + 1)) := by
            rw [← pow_mul, mul_comm]
  have hRnat : paramRounds N M ≤ (κ + 1) * (L + 1) :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hNM
  have hRle : paramRounds N M ≤ (κ + 2) * L := hRnat.trans (by nlinarith)
  exact_mod_cast hRle

/-- **Corollary 2.4 expected-work exponent theorem** (step toward [ChanItakuraMaYu2026], Corollary
2.4, p. 9; tracked in #4667): for any polynomial universe degree `κ`, there exist constants `P₀`
and `K` depending only on `κ` such that for all nonempty `A, B, C` with `P = |A| * |B| ≥ P₀`,
`N = |A| + |B|`, `U ≤ N^κ`, `|C| ≤ N^κ`, and `Bdd U A`, `Bdd U B`, `Bdd U C`, the expected total
bad-bucket pair work plus `TrimmedYates.program` convolution instruction budget across all
`paramRounds N |C|` rounds is at most
`K * (n̂ ^ (1965 / 1000) + N * n̂ ^ (899 / 1000) + |C| * n̂ ^ (965 / 1000))`
where `n̂ = √(|A| * |B|)`. -/
theorem exists_corollary24_work_bound (κ : ℕ) :
    ∃ P₀ : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ {U : ℕ} {A B C : Finset ℤ},
        A.Nonempty → B.Nonempty →
        Bdd U A → Bdd U B → Bdd U C →
        P₀ ≤ #A * #B → U ≤ (#A + #B) ^ κ → #C ≤ (#A + #B) ^ κ →
        let P := #A * #B
        let N := #A + #B
        let nHat := Real.sqrt (P : ℝ)
        let t := paramT P
        let s := paramS P
        let d := paramD P U
        let μ := paramTrials d t
        let R := paramRounds N #C
        expectedTotalWork d t s μ R A B C ≤
          K * (nHat ^ (1965 / 1000 : ℝ) +
            (N : ℝ) * nHat ^ (899 / 1000 : ℝ) +
            (#C : ℝ) * nHat ^ (965 / 1000 : ℝ)) := by
  obtain ⟨L₀, hL₀40, hL₀κ, hwindow⟩ := exists_paramD_window κ
  obtain ⟨Kp, hKp_pos, hKp⟩ := pow_le_const_mul_two_rpow (m := 6) (c := 1 / 10000) (by norm_num)
  let Cpoly : ℝ := 50000000 * ((κ + 2 : ℕ) : ℝ) ^ 2
  refine ⟨2 ^ L₀, Cpoly * Kp + 1, by positivity,
    fun {U A B C} hAne hBne hA hB _ hP₀ hU hC => ?_⟩
  intro P N nHat t s d μ R
  have hP1 : 1 ≤ P := Nat.mul_pos (Finset.card_pos.mpr hAne) (Finset.card_pos.mpr hBne)
  have hNP : N ≤ P + 1 := by
    have hA1 : 1 ≤ #A := Finset.card_pos.mpr hAne
    have hB1 : 1 ≤ #B := Finset.card_pos.mpr hBne
    dsimp only [N, P]
    nlinarith
  set L := Nat.log 2 P
  have hL_ge : L₀ ≤ L := Nat.le_log_of_pow_le Nat.one_lt_two hP₀
  have hL40 : 40000 ≤ L := hL₀40.trans hL_ge
  have hLκ : κ + 2 ≤ L := hL₀κ.trans hL_ge
  have hL40R : (40000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL40
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
  obtain ⟨⟨hd_lo, hd_hi⟩, hlogU⟩ := hwindow hP1 hNP hU hL_ge
  have hd2 : 2 ≤ d := two_le_paramD P U
  have hP_ge : (2 : ℝ) ^ (L : ℝ) ≤ (P : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hnHat_pos : 0 < nHat := Real.sqrt_pos.mpr (by exact_mod_cast hP1)
  have h2L_le_nHat : ∀ α : ℝ, 0 ≤ α → (2 : ℝ) ^ (α * (L : ℝ)) ≤ nHat ^ (2 * α) := by
    intro α hα
    have hsq : nHat ^ (2 : ℝ) = (P : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact Real.sq_sqrt (Nat.cast_nonneg P)
    calc
      (2 : ℝ) ^ (α * (L : ℝ)) = ((2 : ℝ) ^ (L : ℝ)) ^ α := by
            rw [← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ (P : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hP_ge hα
      _ = (nHat ^ (2 : ℝ)) ^ α := by rw [hsq]
      _ = nHat ^ (2 * α) := by rw [← Real.rpow_mul hnHat_pos.le]
  have hR_le : (R : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) :=
    paramRounds_le_of_window hNP hC hLκ
  have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
    push_cast
    linarith [hd_hi]
  have hlow_ub := lowCount_paramD_le hd_lo hd_hi
  have hhigh_ub := highCount_paramT_le hL40
  have hμ_le := paramTrials_le_of_window hP1 hL40 hd_lo hd_hi hlogU
  have hμq_le := paramTrials_mul_queryRatio_le_of_window hP1 hL40 hd_lo hlogU
  have hL6_le : (L : ℝ) ^ 6 ≤ Kp * (2 : ℝ) ^ ((1 / 10000 : ℝ) * (L : ℝ)) :=
    hKp (L : ℝ) (Nat.cast_nonneg L)
  have hL26 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 6 := pow_le_pow_right₀ hL1 (by decide)
  have hL56 : (L : ℝ) ^ 5 ≤ (L : ℝ) ^ 6 := pow_le_pow_right₀ hL1 (by decide)
  have hbad_term :
      (R : ℝ) * ((3 * ((d + 1 : ℕ) : ℝ) * (Nat.log 2 (2 * U) : ℝ) / ((d : ℝ) * (2 ^ d : ℝ))) *
          ((#A : ℝ) ^ 2 * (#B : ℝ) + (#A : ℝ) * (#B : ℝ) ^ 2)) ≤
        24 * ((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 6 * (N : ℝ) *
          (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
    have hd_ratio : ((d + 1 : ℕ) : ℝ) / (d : ℝ) ≤ 2 := by
      have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      rw [div_le_iff₀ hd_pos]
      push_cast
      linarith
    have hlog2U : (Nat.log 2 (2 * U) : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) * (L : ℝ) := by
      have hmono : (Nat.log 2 (2 * U) : ℝ) ≤ (Nat.log 2 (3 * U) : ℝ) := by
        exact_mod_cast Nat.log_mono_right (by omega : 2 * U ≤ 3 * U)
      exact hmono.trans hlogU
    have hP_div := prod_div_two_pow_paramD_le hP1 hL40 hd_lo
    have hsum_fac : (#A : ℝ) ^ 2 * (#B : ℝ) + (#A : ℝ) * (#B : ℝ) ^ 2 = (N : ℝ) * (P : ℝ) := by
      dsimp only [N, P]
      push_cast
      ring
    have hpow_mono : (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) ≤
        (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc
      (R : ℝ) * ((3 * ((d + 1 : ℕ) : ℝ) * (Nat.log 2 (2 * U) : ℝ) / ((d : ℝ) * (2 ^ d : ℝ))) *
          ((#A : ℝ) ^ 2 * (#B : ℝ) + (#A : ℝ) * (#B : ℝ) ^ 2))
          = (R : ℝ) * (3 * (((d + 1 : ℕ) : ℝ) / (d : ℝ)) * (Nat.log 2 (2 * U) : ℝ) *
              (N : ℝ) * ((P : ℝ) / (2 ^ d : ℝ))) := by
            rw [hsum_fac]
            field_simp [hd_pos.ne', h2d_pos.ne']
      _ ≤ (((κ + 2 : ℕ) : ℝ) * (L : ℝ)) * (3 * 2 * (((κ + 2 : ℕ) : ℝ) * (L : ℝ)) *
            (N : ℝ) * (4 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)))) := by gcongr
      _ = 24 * ((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 2 * (N : ℝ) *
            (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ)) := by ring
      _ ≤ 24 * ((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 6 * (N : ℝ) *
            (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) := by gcongr
  have hwork := expectedRoundWork_le (t := t) (s := s) (μ := μ) (C := C) hd2 hA hB
  have htot :
      expectedTotalWork d t s μ R A B C ≤
        (R : ℝ) * ((3 * ((d + 1 : ℕ) : ℝ) * (Nat.log 2 (2 * U) : ℝ) / ((d : ℝ) * (2 ^ d : ℝ))) *
            ((#A : ℝ) ^ 2 * (#B : ℝ) + (#A : ℝ) * (#B : ℝ) ^ 2)) +
        (R : ℝ) * (1500 * ((d + 1 : ℕ) : ℝ) ^ 2 * (μ : ℝ) * (N : ℝ)) +
        (R : ℝ) * (1500 * ((d + 1 : ℕ) : ℝ) ^ 2 * (μ : ℝ) * (lowCount d s : ℝ)) +
        (R : ℝ) * (1500 * ((d + 1 : ℕ) : ℝ) ^ 2 *
            ((μ : ℝ) * ((d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ))) *
            (#C : ℝ) * (highCount (2 * t) s : ℝ)) := by
    unfold expectedTotalWork
    have hmul := mul_le_mul_of_nonneg_left hwork (Nat.cast_nonneg R)
    refine hmul.trans_eq ?_
    have hNcast : (#A : ℝ) + (#B : ℝ) = (N : ℝ) := by
      dsimp only [N]
      push_cast
      rfl
    have h2dcast : (2 ^ d : ℝ) = ((2 ^ d : ℕ) : ℝ) := by norm_cast
    rw [hNcast, h2dcast]
    ring
  have htermN :
      (R : ℝ) * (1500 * ((d + 1 : ℕ) : ℝ) ^ 2 * (μ : ℝ) * (N : ℝ)) ≤
        46081500 * ((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 6 * (N : ℝ) *
          (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) := by
    calc
      (R : ℝ) * (1500 * ((d + 1 : ℕ) : ℝ) ^ 2 * (μ : ℝ) * (N : ℝ))
          ≤ (((κ + 2 : ℕ) : ℝ) * (L : ℝ)) * (1500 * (L : ℝ) ^ 2 *
              (30721 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 3 *
                (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ))) * (N : ℝ)) := by gcongr
      _ = 46081500 * ((κ + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 6 * (N : ℝ) *
            (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ)) := by ring
  have habsorb : ∀ {α β : ℝ}, 0 ≤ β → α + 1 / 10000 ≤ β / 2 →
      (L : ℝ) ^ 6 * (2 : ℝ) ^ (α * (L : ℝ)) ≤ Kp * nHat ^ β := by
    intro α β hβ hαβ
    have hexp : (α + 1 / 10000) * (L : ℝ) ≤ (β / 2) * (L : ℝ) :=
      mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg L)
    calc
      (L : ℝ) ^ 6 * (2 : ℝ) ^ (α * (L : ℝ))
          ≤ Kp * (2 : ℝ) ^ ((1 / 10000 : ℝ) * (L : ℝ)) * (2 : ℝ) ^ (α * (L : ℝ)) := by gcongr
      _ = Kp * (2 : ℝ) ^ ((α + 1 / 10000) * (L : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 2
            ring
      _ ≤ Kp * (2 : ℝ) ^ ((β / 2) * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) hKp_pos.le
      _ ≤ Kp * nHat ^ β := by
            have h := h2L_le_nHat (β / 2) (by linarith)
            rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
            gcongr
  have htermLow :
      (R : ℝ) * (1500 * ((d + 1 : ℕ) : ℝ) ^ 2 * (μ : ℝ) * (lowCount d s : ℝ)) ≤
        Cpoly * Kp * nHat ^ (1965 / 1000 : ℝ) := by
    have hC : 46081500 * ((κ + 2 : ℕ) : ℝ) ^ 2 ≤ Cpoly :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    have hpow := habsorb (α := 982391 / 1000000) (β := 1965 / 1000) (by norm_num) (by norm_num)
    calc
      (R : ℝ) * (1500 * ((d + 1 : ℕ) : ℝ) ^ 2 * (μ : ℝ) * (lowCount d s : ℝ))
          ≤ (((κ + 2 : ℕ) : ℝ) * (L : ℝ)) * (1500 * (L : ℝ) ^ 2 *
              (30721 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 3 *
                (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ))) *
              (2 : ℝ) ^ ((533129 / 1000000 : ℝ) * (L : ℝ))) := by gcongr
      _ = (46081500 * ((κ + 2 : ℕ) : ℝ) ^ 2) *
            ((L : ℝ) ^ 6 * (2 : ℝ) ^ ((982391 / 1000000 : ℝ) * (L : ℝ))) := by
            rw [show (982391 / 1000000 : ℝ) * (L : ℝ) =
                (449262 / 1000000 : ℝ) * (L : ℝ) + (533129 / 1000000 : ℝ) * (L : ℝ) by ring,
              Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            ring
      _ ≤ Cpoly * (Kp * nHat ^ (1965 / 1000 : ℝ)) := by gcongr
      _ = Cpoly * Kp * nHat ^ (1965 / 1000 : ℝ) := by ring
  have htermAllN :
      (R : ℝ) * ((3 * ((d + 1 : ℕ) : ℝ) * (Nat.log 2 (2 * U) : ℝ) / ((d : ℝ) * (2 ^ d : ℝ))) *
          ((#A : ℝ) ^ 2 * (#B : ℝ) + (#A : ℝ) * (#B : ℝ) ^ 2)) +
      (R : ℝ) * (1500 * ((d + 1 : ℕ) : ℝ) ^ 2 * (μ : ℝ) * (N : ℝ)) ≤
        Cpoly * Kp * ((N : ℝ) * nHat ^ (899 / 1000 : ℝ)) := by
    have hC : 46081524 * ((κ + 2 : ℕ) : ℝ) ^ 2 ≤ Cpoly :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    have hpow := habsorb (α := 449262 / 1000000) (β := 899 / 1000) (by norm_num) (by norm_num)
    calc
      _ ≤ (46081524 * ((κ + 2 : ℕ) : ℝ) ^ 2) * (N : ℝ) *
            ((L : ℝ) ^ 6 * (2 : ℝ) ^ ((449262 / 1000000 : ℝ) * (L : ℝ))) := by
            linarith [hbad_term, htermN]
      _ ≤ Cpoly * (N : ℝ) * (Kp * nHat ^ (899 / 1000 : ℝ)) := by gcongr
      _ = Cpoly * Kp * ((N : ℝ) * nHat ^ (899 / 1000 : ℝ)) := by ring
  have htermC :
      (R : ℝ) * (1500 * ((d + 1 : ℕ) : ℝ) ^ 2 *
          ((μ : ℝ) * ((d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ))) *
          (#C : ℝ) * (highCount (2 * t) s : ℝ)) ≤
        Cpoly * Kp * ((#C : ℝ) * nHat ^ (965 / 1000 : ℝ)) := by
    have hC : 2977500 * ((κ + 2 : ℕ) : ℝ) ^ 2 ≤ Cpoly :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    have hpow := habsorb (α := 4824 / 10000) (β := 965 / 1000) (by norm_num) (by norm_num)
    calc
      (R : ℝ) * (1500 * ((d + 1 : ℕ) : ℝ) ^ 2 *
          ((μ : ℝ) * ((d.choose (2 * t) : ℝ) / ((2 ^ d : ℕ) : ℝ))) *
          (#C : ℝ) * (highCount (2 * t) s : ℝ))
          ≤ (((κ + 2 : ℕ) : ℝ) * (L : ℝ)) * (1500 * (L : ℝ) ^ 2 *
              (1985 * ((κ + 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((4 / 10 : ℝ) * (L : ℝ))) *
              (#C : ℝ) * (2 : ℝ) ^ ((824 / 10000 : ℝ) * (L : ℝ))) := by gcongr
      _ = (2977500 * ((κ + 2 : ℕ) : ℝ) ^ 2) * (#C : ℝ) *
            ((L : ℝ) ^ 5 * (2 : ℝ) ^ ((4824 / 10000 : ℝ) * (L : ℝ))) := by
            rw [show (4824 / 10000 : ℝ) * (L : ℝ) =
                (4 / 10 : ℝ) * (L : ℝ) + (824 / 10000 : ℝ) * (L : ℝ) by ring,
              Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            ring
      _ ≤ Cpoly * (#C : ℝ) *
            ((L : ℝ) ^ 6 * (2 : ℝ) ^ ((4824 / 10000 : ℝ) * (L : ℝ))) := by gcongr
      _ ≤ Cpoly * (#C : ℝ) * (Kp * nHat ^ (965 / 1000 : ℝ)) := by gcongr
      _ = Cpoly * Kp * ((#C : ℝ) * nHat ^ (965 / 1000 : ℝ)) := by ring
  have hsum_nonneg : 0 ≤ nHat ^ (1965 / 1000 : ℝ) + (N : ℝ) * nHat ^ (899 / 1000 : ℝ) +
      (#C : ℝ) * nHat ^ (965 / 1000 : ℝ) := by positivity
  linarith [htot, htermAllN, htermLow, htermC,
    mul_le_mul_of_nonneg_right (show Cpoly * Kp ≤ Cpoly * Kp + 1 by linarith) hsum_nonneg]

/-- **Balanced 3SUM specialization of Corollary 2.4** (step toward [ChanItakuraMaYu2026], §2.2,
p. 9; tracked in #4667): when `|A| = |B| = |C| = n` and `U ≤ (2 * n)^κ`, the expected total
bad-bucket pair work and `TrimmedYates.program` convolution instruction budget across all
`paramRounds (2 * n) n` rounds is `O_κ(n ^ (1965 / 1000))` (strictly subquadratic with exponent
saving `0.035 > 0`), while `prob_error_amplified_param_le` guarantees error probability at most
`1 / (2 * n)` and zero false positives. -/
theorem exists_corollary24_balanced_bound (κ : ℕ) :
    ∃ n₀ : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ {n U : ℕ} {A B C : Finset ℤ},
        n₀ ≤ n → #A = n → #B = n → #C = n →
        Bdd U A → Bdd U B → Bdd U C → U ≤ (2 * n) ^ κ →
        let P := n * n
        expectedTotalWork (paramD P U) (paramT P) (paramS P)
            (paramTrials (paramD P U) (paramT P)) (paramRounds (2 * n) n) A B C ≤
          K * (n : ℝ) ^ (1965 / 1000 : ℝ) := by
  obtain ⟨P₀, K, hKpos, hbound⟩ := exists_corollary24_work_bound (max 1 κ)
  refine ⟨max 1 (P₀ + 1), 4 * K, by positivity,
    fun {n U A B C} hn hA_c hB_c hC_c hA hB hC hU => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hP₀ : P₀ ≤ #A * #B := by
    rw [hA_c, hB_c]
    have : P₀ + 1 ≤ n := (le_max_right 1 _).trans hn
    nlinarith
  have hN_eq : #A + #B = 2 * n := by omega
  have hU' : U ≤ (#A + #B) ^ max 1 κ := by
    rw [hN_eq]
    exact hU.trans (Nat.pow_le_pow_right (by omega) (le_max_right 1 κ))
  have hC' : #C ≤ (#A + #B) ^ max 1 κ := by
    rw [hC_c, hN_eq]
    exact (by omega : n ≤ 2 * n).trans (Nat.le_self_pow (by omega) (2 * n))
  have hmain := hbound hAne hBne hA hB hC hP₀ hU' hC'
  dsimp only at hmain
  rw [hA_c, hB_c, hC_c, show n + n = 2 * n by omega] at hmain
  have hsqrt : Real.sqrt ((n * n : ℕ) : ℝ) = (n : ℝ) := by
    push_cast
    exact Real.sqrt_mul_self (Nat.cast_nonneg n)
  rw [hsqrt] at hmain
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1 : (2 * n : ℕ) * (n : ℝ) ^ (899 / 1000 : ℝ) ≤ 2 * (n : ℝ) ^ (1965 / 1000 : ℝ) := by
    push_cast
    have hmul : (n : ℝ) * (n : ℝ) ^ (899 / 1000 : ℝ) = (n : ℝ) ^ (1899 / 1000 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    have hle : (n : ℝ) ^ (1899 / 1000 : ℝ) ≤ (n : ℝ) ^ (1965 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    linarith
  have h2 : (n : ℝ) * (n : ℝ) ^ (965 / 1000 : ℝ) = (n : ℝ) ^ (1965 / 1000 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have hsum :
      (n : ℝ) ^ (1965 / 1000 : ℝ) + ((2 * n : ℕ) : ℝ) * (n : ℝ) ^ (899 / 1000 : ℝ) +
        (n : ℝ) * (n : ℝ) ^ (965 / 1000 : ℝ) ≤ 4 * (n : ℝ) ^ (1965 / 1000 : ℝ) := by
    linarith
  exact hmain.trans (by nlinarith)

end Cslib.Algorithms.ThreeSum.SubsetConv
