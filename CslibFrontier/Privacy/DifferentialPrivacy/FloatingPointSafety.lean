/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.TabularCombinators
public import Mathlib.Algebra.Order.Round
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-point safety, precision attacks, and sensitivity underestimation

This module formalizes finite-precision floating-point vulnerabilities and sensitivity-safety
mitigations for differential privacy, building on `Cslib.Privacy`'s discrete Laplace
(`DiscreteLaplace.lean`) and OpenDP combinator (`Combinators.lean`, `TabularCombinators.lean`)
layers:

1. **Binary floating-point representation and rounding (`BinFloat`):**
   * `IsNormalFloat k eMin eMax x` and `IsNormalBinFloat k x`: normal binary floating-point numbers
     with `k`-bit mantissa `(-1)^s · (1 + m · 2^{-k}) · 2^e`
     [CasacubertaShoemateVadhanWagaman2022, Definition 2.25, p. 30] and their ULP characterization
     `isNormalBinFloat_iff_isIntMultiple` / `isNormalFloat_iff_isIntMultiple`
     [CasacubertaShoemateVadhanWagaman2022, Lemma 2.27, p. 31].
   * `IsNearestBinFloat k x r` and `IsBankersRound k x r`: nearest-float and ties-to-even banker's
     rounding predicates [CasacubertaShoemateVadhanWagaman2022, Definition 2.33, p. 32], together
     with existence (`exists_bankersRound`), relative error `|r - x| ≤ 2^{-(k + 1)} · |x|`
     (`abs_sub_le_unitRoundoff_mul`), and midpoint/upper-half rounding laws
     (`isBankersRound_midpoint_even`, `isNearestBinFloat_upper_half`).
2. **Precision-based floating-point privacy attack (`PrecisionAttack`):**
   * `fpAdd_isIntMultiple_half_ulp` [HaneyDesfontainesHartmanShresthaHay2022, Appendix A,
     Theorem 2, p. 10]: for any `k`-bit binary floats `x ≠ 0` (in binade `[2^e, 2^{e+1})`) and `y`,
     every nearest-float sum `r` of `x + y` is an integer multiple of `ulp(x) / 2 = 2^{e - k - 1}`.
   * `not_differentiallyPrivate_fpAddNoise_of_not_intMultiple` and
     `not_differentiallyPrivate_zero_fpAddNoise` [HaneyDesfontainesHartmanShresthaHay2022, §2,
     p. 3 & Appendix A, p. 10]: adding any floating-point noise assigning positive mass `p` outside
     `2^{-(k+1)} ℤ` to a `0`/`1` query breaks `(ε, δ)`-DP for every `ε` and every `δ < p` (and
     breaks pure `(ε, 0)`-DP for every `ε`).
3. **Floating-point sensitivity underestimation and accuracy-to-sensitivity bounds
   (`FloatSummation`):**
   * `exists_fpSum_sensitivity_blowup` [CasacubertaShoemateVadhanWagaman2022, Theorem 5.12 &
     Remark 5.15, pp. 43–45]: for any `1 < j` with `2 j < k + 1`, `n = 2^j + 1`, and any banker's
     rounding `bround`, there exist Hamming-adjacent `[L, U]`-bounded normal `k`-bit float datasets
     whose iterative (and idealized compensated) sum diverges by `(n - 1) · (U - L)`.
   * `sensitivity_of_approx`, `approxTransformation`, `fpIterSum_sub_sum_le`,
     `fpSum_sub_sum_le`, `fpBoundedSum_accuracy_le`, `fpBoundedSum_sensitivity_le`, and
     `fpBoundedSumTransformation` [CasacubertaShoemateVadhanWagaman2022, Lemma 6.21, Theorem
     6.22(1), Theorem 6.23(1), pp. 64–66]: exact `((1 + u)^{n - 1} - 1)` error recurrence and
     explicit `n^2 / 2^{k + 1}` (resp. `(U - L) + n^2 / 2^k`) upper bounds under `n (n - 1) ≤
     2^{k + 1}`, packaged as an OpenDP `Transformation`.
   * `float2IntTransformation`, `float2IntLaplaceMeasurement`, `float2Int_sum_sensitivity_le`,
     `differentiallyPrivate_float2IntLaplaceMeasurement`, `float2Int_sum_error_le`, and
     `float2IntLaplaceMeasurement_accuracy` [CasacubertaShoemateVadhanWagaman2022, Method 6.40,
     Theorem 6.42, Corollaries 6.43–6.44, Theorem 6.47, pp. 76–78]: fixed-point reduction to
     clamped integer summation + `discreteLaplace` + deterministic rescaling, achieving exact pure
     `(ε, 0)`-DP and `≤ n D / 2` discretization error.

**Scope and model disclosures:** Normal binary floating-point numbers (`IsBinFloat k`) omit
subnormals, signed zeros, `±∞`, and `NaN` (matching the explicit simplification in
[HaneyDesfontainesHartmanShresthaHay2022, Appendix A, p. 10] and the no-overflow normal-float
regime of [CasacubertaShoemateVadhanWagaman2022, §§2.5.1, 5.4, 6.5]). For Theorem 6.22(1) and
Theorem 6.23(1), we prove both the unconditional exact recurrence bound `((1 + 2^{-(k+1)})^{n-1} -
1) · n · max |L| |U|` from the p. 65 proof and the quadratic `n^2 / 2^{k+1}` (resp. `n^2 / 2^k`)
simplification under the explicit range guard `n * (n - 1) ≤ 2 ^ (k + 1)`. This guard is a
sufficient hypothesis for the quadratic simplification of the exact recurrence, tight up to a
constant factor for that route (`(1 + u)^{n-1} - 1 ≤ n * u` already fails once
`(n - 1)^2 ≳ 2^{k+2}`, covering `n ≲ 9.5 × 10^7` for IEEE-754 doubles `k = 52`); the printed
unconditional statement is not formalized.

## Main definitions

* `Cslib.Privacy.IsNormalBinFloat`, `Cslib.Privacy.IsNormalFloat`, `Cslib.Privacy.IsBinFloat`,
  `Cslib.Privacy.IsIntMultiple`: normal `k`-bit binary floating-point numbers and grid multiples.
* `Cslib.Privacy.IsNearestBinFloat`, `Cslib.Privacy.HasEvenMantissa`,
  `Cslib.Privacy.IsBankersRound`: nearest-float and ties-to-even banker's rounding predicates.
* `Cslib.Privacy.fpIterSum`, `Cslib.Privacy.fpSum`, `Cslib.Privacy.approxTransformation`,
  `Cslib.Privacy.fpBoundedSumTransformation`: iterative floating-point summation and OpenDP
  sensitivity-inflation combinators.
* `Cslib.Privacy.float2Int`, `Cslib.Privacy.float2IntTransformation`,
  `Cslib.Privacy.float2IntLaplaceMeasurement`: float-to-integer fixed-point reduction.

## Main results

* `Cslib.Privacy.isNormalBinFloat_iff_isIntMultiple`,
  `Cslib.Privacy.isNormalFloat_iff_isIntMultiple`: ULP characterization of normal floats
  [CasacubertaShoemateVadhanWagaman2022, Lemma 2.27].
* `Cslib.Privacy.fpAdd_isIntMultiple_half_ulp`: floating-point sum granularity
  [HaneyDesfontainesHartmanShresthaHay2022, Appendix A, Theorem 2].
* `Cslib.Privacy.not_differentiallyPrivate_fpAddNoise_of_not_intMultiple`,
  `Cslib.Privacy.not_differentiallyPrivate_zero_fpAddNoise`: precision-based attack breaking
  `(ε, δ)`-DP and pure `(ε, 0)`-DP [HaneyDesfontainesHartmanShresthaHay2022, §2 & Appendix A].
* `Cslib.Privacy.exists_fpSum_sensitivity_blowup`: `(n - 1)` sensitivity blow-up for iterative and
  idealized compensated floating-point bounded sum [CasacubertaShoemateVadhanWagaman2022,
  Theorem 5.12 & Remark 5.15].
* `Cslib.Privacy.sensitivity_of_approx`, `Cslib.Privacy.fpSum_sub_sum_le`,
  `Cslib.Privacy.fpBoundedSum_accuracy_le`, `Cslib.Privacy.fpBoundedSum_sensitivity_le`:
  accuracy-to-sensitivity and iterative summation bounds [CasacubertaShoemateVadhanWagaman2022,
  Lemma 6.21, Theorem 6.22(1), Theorem 6.23(1)].
* `Cslib.Privacy.float2Int_sum_sensitivity_le`,
  `Cslib.Privacy.differentiallyPrivate_float2IntLaplaceMeasurement`,
  `Cslib.Privacy.float2Int_sum_error_le`, `Cslib.Privacy.float2IntLaplaceMeasurement_accuracy`:
  float-to-integer sensitivity, pure DP, and discretization accuracy
  [CasacubertaShoemateVadhanWagaman2022, Method 6.40, Theorem 6.42, Corollaries 6.43–6.44,
  Theorem 6.47].

## References

* [S. Casacuberta, M. Shoemate, S. Vadhan, and C. Wagaman, *Widespread Underestimation of
  Sensitivity in Differentially Private Libraries and How to Fix
  It*][CasacubertaShoemateVadhanWagaman2022]
* [S. Haney, D. Desfontaines, L. Hartman, R. Shrestha, and M. Hay, *Precision-based attacks and
  interval refining: how to break, then fix, differential privacy on finite
  computers*][HaneyDesfontainesHartmanShresthaHay2022]
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Cslib.Privacy

section BinFloat

/-- A real number `x` is an integer multiple of `u`. -/
@[expose] def IsIntMultiple (u x : ℝ) : Prop :=
  ∃ z : ℤ, x = (z : ℝ) * u

/-- Normal `k`-bit mantissa binary floating-point number with exponent `e ∈ [eMin, eMax]`:
`x = (-1)^s · (1 + m · 2^{-k}) · 2^e` with `0 ≤ m < 2^k`
[CasacubertaShoemateVadhanWagaman2022, Definition 2.25, p. 30]. -/
@[expose] def IsNormalFloat (k : ℕ) (eMin eMax : ℤ) (x : ℝ) : Prop :=
  ∃ (s : Bool) (e : ℤ) (m : ℕ), eMin ≤ e ∧ e ≤ eMax ∧ m < 2 ^ k ∧
    x = (if s then (-1 : ℝ) else 1) * (1 + (m : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) * (2 : ℝ) ^ e

/-- Unbounded-exponent normal `k`-bit mantissa binary floating-point number:
`x = (-1)^s · (1 + m · 2^{-k}) · 2^e` with `0 ≤ m < 2^k`. -/
@[expose] def IsNormalBinFloat (k : ℕ) (x : ℝ) : Prop :=
  ∃ (s : Bool) (e : ℤ) (m : ℕ), m < 2 ^ k ∧
    x = (if s then (-1 : ℝ) else 1) * (1 + (m : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) * (2 : ℝ) ^ e

/-- Normal `k`-bit binary floating-point numbers augmented with `0` (omitting subnormals and `±∞`,
matching [HaneyDesfontainesHartmanShresthaHay2022, Appendix A, p. 10]). -/
@[expose] def IsBinFloat (k : ℕ) (x : ℝ) : Prop :=
  x = 0 ∨ IsNormalBinFloat k x

/-- `r` is a nearest `k`-bit binary floating-point number to `x`. -/
@[expose] def IsNearestBinFloat (k : ℕ) (x r : ℝ) : Prop :=
  IsBinFloat k r ∧ ∀ y, IsBinFloat k y → |r - x| ≤ |y - x|

/-- A `k`-bit binary float `r` has an even least-significant mantissa bit (`0`, or an integer
multiple of `2 · ulp(r)`). For `k = 0`, no nonzero float satisfies `HasEvenMantissa 0`. -/
@[expose] def HasEvenMantissa (k : ℕ) (r : ℝ) : Prop :=
  r = 0 ∨ ∃ (e : ℤ) (z : ℤ),
    (2 : ℝ) ^ e ≤ |r| ∧ |r| < (2 : ℝ) ^ (e + 1) ∧ r = (2 * z : ℝ) * (2 : ℝ) ^ (e - k)

/-- Ties-to-even banker's rounding predicate on `k`-bit binary floats
[CasacubertaShoemateVadhanWagaman2022, Definition 2.33, p. 32]: `r` is a nearest float to `x`,
and any tie with a distinct nearest float is broken in favor of an even mantissa. Note that
`exists_bankersRound` requires `1 ≤ k` because `HasEvenMantissa 0` has no nonzero witnesses at
ties. -/
@[expose] def IsBankersRound (k : ℕ) (x r : ℝ) : Prop :=
  IsNearestBinFloat k x r ∧ ∀ r', IsNearestBinFloat k x r' → r' ≠ r → HasEvenMantissa k r

private theorem two_zpow_pos (e : ℤ) : (0 : ℝ) < (2 : ℝ) ^ e := by positivity

private theorem two_zpow_ne_zero : (2 : ℝ) ≠ 0 := by norm_num

private theorem zpow_eq_pow_mul_zpow (k : ℕ) (e : ℤ) :
    (2 : ℝ) ^ e = (2 : ℝ) ^ k * (2 : ℝ) ^ (e - k) := by
  rw [← zpow_natCast, ← zpow_add₀ two_zpow_ne_zero, add_sub_cancel]

private theorem zpow_succ_eq_pow_mul_zpow (k : ℕ) (e : ℤ) :
    (2 : ℝ) ^ (e + 1) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (e - k) := by
  rw [← zpow_natCast, ← zpow_add₀ two_zpow_ne_zero]
  congr 1
  omega

private theorem two_pow_mul_zpow {a : ℕ} {b c : ℤ} (h : (a : ℤ) + b = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by
  rw [← zpow_natCast, ← zpow_add₀ two_zpow_ne_zero, h]

private theorem two_zpow_mul_zpow {a b c : ℤ} (h : a + b = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by
  rw [← zpow_add₀ two_zpow_ne_zero, h]

private theorem exists_binade {x : ℝ} (hx : x ≠ 0) :
    ∃ e : ℤ, (2 : ℝ) ^ e ≤ |x| ∧ |x| < (2 : ℝ) ^ (e + 1) := by
  have hpos : 0 < |x| := abs_pos.mpr hx
  refine ⟨⌊Real.logb 2 |x|⌋, ?_, ?_⟩
  · calc (2 : ℝ) ^ (⌊Real.logb 2 |x|⌋ : ℤ)
        = (2 : ℝ) ^ (⌊Real.logb 2 |x|⌋ : ℝ) := (Real.rpow_intCast 2 _).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 |x|) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _)
      _ = |x| := Real.rpow_logb (by norm_num) (by norm_num) hpos
  · calc |x| = (2 : ℝ) ^ (Real.logb 2 |x|) := (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
      _ < (2 : ℝ) ^ ((⌊Real.logb 2 |x|⌋ : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Int.lt_floor_add_one _)
      _ = (2 : ℝ) ^ (⌊Real.logb 2 |x|⌋ + 1 : ℤ) := by
          rw [← Real.rpow_intCast]
          push_cast
          rfl

private theorem binade_unique {x : ℝ} {e₁ e₂ : ℤ}
    (h₁ : (2 : ℝ) ^ e₁ ≤ |x| ∧ |x| < (2 : ℝ) ^ (e₁ + 1))
    (h₂ : (2 : ℝ) ^ e₂ ≤ |x| ∧ |x| < (2 : ℝ) ^ (e₂ + 1)) : e₁ = e₂ := by
  have h12 : e₁ < e₂ + 1 :=
    (zpow_lt_zpow_iff_right₀ (a := (2 : ℝ)) (by norm_num)).mp (h₁.1.trans_lt h₂.2)
  have h21 : e₂ < e₁ + 1 :=
    (zpow_lt_zpow_iff_right₀ (a := (2 : ℝ)) (by norm_num)).mp (h₂.1.trans_lt h₁.2)
  omega

private theorem isIntMultiple_zpow_of_le {a b : ℤ} {x : ℝ} (hle : b ≤ a)
    (h : IsIntMultiple ((2 : ℝ) ^ a) x) : IsIntMultiple ((2 : ℝ) ^ b) x := by
  rcases h with ⟨z, rfl⟩
  have hdiff : a = (a - b).toNat + b := by omega
  refine ⟨z * (2 : ℤ) ^ (a - b).toNat, ?_⟩
  conv_lhs => rw [hdiff, zpow_add₀ two_zpow_ne_zero, zpow_natCast]
  push_cast
  ring

private theorem isIntMultiple_neg {u x : ℝ} (h : IsIntMultiple u x) : IsIntMultiple u (-x) := by
  rcases h with ⟨z, rfl⟩
  refine ⟨-z, ?_⟩
  push_cast
  ring

private theorem isIntMultiple_add {u x y : ℝ} (hx : IsIntMultiple u x) (hy : IsIntMultiple u y) :
    IsIntMultiple u (x + y) := by
  rcases hx with ⟨zx, rfl⟩
  rcases hy with ⟨zy, rfl⟩
  refine ⟨zx + zy, ?_⟩
  push_cast
  ring

private theorem isNormalBinFloat_zpow (k : ℕ) (e : ℤ) : IsNormalBinFloat k ((2 : ℝ) ^ e) :=
  ⟨false, e, 0, by positivity, by simp⟩

private theorem isBinFloat_zpow (k : ℕ) (e : ℤ) : IsBinFloat k ((2 : ℝ) ^ e) :=
  Or.inr (isNormalBinFloat_zpow k e)

private theorem isBinFloat_neg {k : ℕ} {x : ℝ} (hx : IsBinFloat k x) : IsBinFloat k (-x) := by
  rcases hx with rfl | ⟨s, e, m, hm, rfl⟩
  · exact Or.inl neg_zero
  · refine Or.inr ⟨!s, e, m, hm, ?_⟩
    cases s <;> simp <;> ring

private theorem isNearestBinFloat_neg {k : ℕ} {x r : ℝ} (h : IsNearestBinFloat k x r) :
    IsNearestBinFloat k (-x) (-r) := by
  refine ⟨isBinFloat_neg h.1, fun y hy => ?_⟩
  rw [show -r - -x = -(r - x) by ring, abs_neg, show y - -x = -(-y - x) by ring, abs_neg]
  exact h.2 (-y) (isBinFloat_neg hy)

private theorem isNearestBinFloat_eq_self {k : ℕ} {x r : ℝ} (hx : IsBinFloat k x)
    (h : IsNearestBinFloat k x r) : r = x :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using h.2 x hx))

private theorem normalFloat_binade {k : ℕ} {s : Bool} {e : ℤ} {m : ℕ} (hm : m < 2 ^ k) :
    let x := (if s then (-1 : ℝ) else 1) * (1 + (m : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) * (2 : ℝ) ^ e
    (2 : ℝ) ^ e ≤ |x| ∧ |x| < (2 : ℝ) ^ (e + 1) := by
  intro x
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  have hm_lt : (m : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) < 1 := by
    have hm' : (m : ℝ) < (2 : ℝ) ^ (k : ℤ) := by exact_mod_cast hm
    calc (m : ℝ) * (2 : ℝ) ^ (-(k : ℤ))
        < (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-(k : ℤ)) :=
          mul_lt_mul_of_pos_right hm' (two_zpow_pos _)
      _ = 1 := by rw [← zpow_add₀ two_zpow_ne_zero, add_neg_cancel, zpow_zero]
  have hs_abs : |(if s then (-1 : ℝ) else 1)| = 1 := by cases s <;> norm_num
  have habs : |x| = (1 + (m : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) * (2 : ℝ) ^ e := by
    dsimp only [x]
    rw [abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos (by linarith), abs_of_pos (two_zpow_pos e)]
  refine ⟨?_, ?_⟩
  · rw [habs]
    nlinarith [two_zpow_pos e]
  · rw [habs, zpow_add_one₀ two_zpow_ne_zero]
    nlinarith [two_zpow_pos e]

/-- **ULP characterization of normal binary floats**
[CasacubertaShoemateVadhanWagaman2022, Lemma 2.27, p. 31]: for `x` in binade `[2^e, 2^{e+1})`,
`x` is a normal `k`-bit binary float if and only if `x` is an integer multiple of
`ulp(x) = 2^{e - k}`. -/
theorem isNormalBinFloat_iff_isIntMultiple (k : ℕ) {x : ℝ} {e : ℤ}
    (hlo : (2 : ℝ) ^ e ≤ |x|) (hhi : |x| < (2 : ℝ) ^ (e + 1)) :
    IsNormalBinFloat k x ↔ IsIntMultiple ((2 : ℝ) ^ (e - k)) x := by
  constructor
  · rintro ⟨s, e', m, hm, rfl⟩
    have he' : e' = e := binade_unique (normalFloat_binade hm) ⟨hlo, hhi⟩
    subst he'
    refine ⟨(if s then (-1 : ℤ) else 1) * ((2 : ℤ) ^ k + m), ?_⟩
    have hpow := zpow_eq_pow_mul_zpow k e'
    have hpow2 : (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ e' = (2 : ℝ) ^ (e' - k) := by
      rw [← zpow_add₀ two_zpow_ne_zero]
      congr 1
      omega
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_neg,
      Int.cast_one, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] <;>
      nlinarith [hpow, hpow2]
  · rintro ⟨z, rfl⟩
    have hpos := two_zpow_pos (e - k)
    have hscale1 := zpow_eq_pow_mul_zpow k e
    have hscale2 := zpow_succ_eq_pow_mul_zpow k e
    rw [abs_mul, abs_of_pos hpos, ← Int.cast_abs, ← Nat.cast_natAbs] at hlo hhi
    have hnat_lo : 2 ^ k ≤ z.natAbs := by
      exact_mod_cast (show ((2 ^ k : ℕ) : ℝ) ≤ (z.natAbs : ℝ) by cast_nlinarith [hlo, hscale1])
    have hnat_hi : z.natAbs < 2 ^ (k + 1) := by
      have : (z.natAbs : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by cast_nlinarith [hhi, hscale2]
      exact_mod_cast this
    refine ⟨decide (z < 0), e, z.natAbs - 2 ^ k, by omega, ?_⟩
    have hcast : ((z.natAbs - 2 ^ k : ℕ) : ℝ) = (z.natAbs : ℝ) - (2 : ℝ) ^ k := by
      rw [Nat.cast_sub hnat_lo, Nat.cast_pow, Nat.cast_ofNat]
    have hpow2 : (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ e = (2 : ℝ) ^ (e - k) := by
      rw [← zpow_add₀ two_zpow_ne_zero]
      congr 1
      omega
    have hpow1 : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ two_zpow_ne_zero, add_neg_cancel, zpow_zero]
    rw [mul_assoc, hcast, sub_mul, hpow1, add_sub_cancel, mul_assoc, hpow2]
    by_cases hz : z < 0
    · simp only [hz, decide_true, ↓reduceIte, neg_one_mul]
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hz)]
      ring
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast not_lt.mp hz)]

/-- Finite-exponent version of [CasacubertaShoemateVadhanWagaman2022, Lemma 2.27, p. 31]: for `x`
in binade `[2^e, 2^{e+1})`, `IsNormalFloat k eMin eMax x` holds iff `x` is an integer multiple of
`2^{e - k}` and `eMin ≤ e ≤ eMax`. -/
theorem isNormalFloat_iff_isIntMultiple (k : ℕ) (eMin eMax : ℤ) {x : ℝ} {e : ℤ}
    (hlo : (2 : ℝ) ^ e ≤ |x|) (hhi : |x| < (2 : ℝ) ^ (e + 1)) :
    IsNormalFloat k eMin eMax x ↔
      IsIntMultiple ((2 : ℝ) ^ (e - k)) x ∧ eMin ≤ e ∧ e ≤ eMax := by
  constructor
  · rintro ⟨s, e', m, hmin, hmax, hm, rfl⟩
    have he' : e' = e := binade_unique (normalFloat_binade hm) ⟨hlo, hhi⟩
    subst he'
    exact ⟨(isNormalBinFloat_iff_isIntMultiple k hlo hhi).mp ⟨s, e', m, hm, rfl⟩, hmin, hmax⟩
  · rintro ⟨hint, hmin, hmax⟩
    obtain ⟨s, e', m, hm, hxeq⟩ := (isNormalBinFloat_iff_isIntMultiple k hlo hhi).mpr hint
    have he' : e' = e := binade_unique (hxeq ▸ normalFloat_binade hm) ⟨hlo, hhi⟩
    subst he'
    exact ⟨s, e', m, hmin, hmax, hm, hxeq⟩

private theorem isBinFloat_intMultiple_of_range {k : ℕ} {e z : ℤ}
    (hlo : (2 : ℤ) ^ k ≤ z.natAbs) (hhi : z.natAbs ≤ (2 : ℤ) ^ (k + 1)) :
    IsBinFloat k ((z : ℝ) * (2 : ℝ) ^ (e - k)) := by
  have hpos := two_zpow_pos (e - k)
  rcases lt_or_eq_of_le hhi with hlt | heq
  · have hloR : (2 : ℝ) ^ e ≤ |(z : ℝ) * (2 : ℝ) ^ (e - k)| := by
      rw [abs_mul, abs_of_pos hpos, ← Int.cast_abs, ← Nat.cast_natAbs, zpow_eq_pow_mul_zpow k e]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hpos.le
    have hhiR : |(z : ℝ) * (2 : ℝ) ^ (e - k)| < (2 : ℝ) ^ (e + 1) := by
      rw [abs_mul, abs_of_pos hpos, ← Int.cast_abs, ← Nat.cast_natAbs,
        zpow_succ_eq_pow_mul_zpow k e]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hpos
    exact Or.inr ((isNormalBinFloat_iff_isIntMultiple k hloR hhiR).mpr ⟨z, rfl⟩)
  · have habs : |(z : ℝ)| = (2 : ℝ) ^ (k + 1) := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast heq
    have hpow := (zpow_succ_eq_pow_mul_zpow k e).symm
    rcases abs_cases (z : ℝ) with ⟨hz, _⟩ | ⟨hz, _⟩
    · rw [← hz, habs, hpow]
      exact isBinFloat_zpow k (e + 1)
    · rw [show (z : ℝ) = -((2 : ℝ) ^ (k + 1)) by linarith, neg_mul, hpow]
      exact isBinFloat_neg (isBinFloat_zpow k (e + 1))

/-- **Relative rounding error of nearest-float rounding**
[CasacubertaShoemateVadhanWagaman2022, §1.6, p. 11]: every nearest `k`-bit binary float `r` to `x`
satisfies `|r - x| ≤ 2^{-(k + 1)} · |x|`. -/
theorem abs_sub_le_unitRoundoff_mul {k : ℕ} {x r : ℝ} (h : IsNearestBinFloat k x r) :
    |r - x| ≤ (2 : ℝ) ^ (-(k + 1 : ℤ)) * |x| := by
  by_cases hx : x = 0
  · subst hx
    rw [isNearestBinFloat_eq_self (Or.inl rfl) h]
    simp
  · obtain ⟨e, hlo, hhi⟩ := exists_binade hx
    set u : ℝ := (2 : ℝ) ^ (e - k)
    have hu : 0 < u := two_zpow_pos (e - k)
    set z : ℤ := round (x / u)
    have hscale1 : (2 : ℝ) ^ k ≤ |x / u| := by
      rw [abs_div, abs_of_pos hu, le_div_iff₀ hu, ← zpow_eq_pow_mul_zpow k e]
      exact hlo
    have hscale2 : |x / u| < (2 : ℝ) ^ (k + 1) := by
      rw [abs_div, abs_of_pos hu, div_lt_iff₀ hu, ← zpow_succ_eq_pow_mul_zpow k e]
      exact hhi
    have hz_dist : |x / u - z| ≤ 1 / 2 := abs_sub_round (x / u)
    have hz_abs_eq : ((z.natAbs : ℤ) : ℝ) = |(z : ℝ)| := by
      rw [Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs]
    have hz_lo : (2 : ℤ) ^ k ≤ z.natAbs := by
      have h1 : (2 : ℝ) ^ k - 1 / 2 ≤ |(z : ℝ)| := by
        linarith [abs_sub_abs_le_abs_sub (x / u) (z : ℝ)]
      have h3 : (2 : ℤ) ^ k - 1 < (z.natAbs : ℤ) := by
        exact_mod_cast (show (((2 : ℤ) ^ k - 1 : ℤ) : ℝ) < ((z.natAbs : ℤ) : ℝ) by
          cast_linarith [h1, hz_abs_eq])
      omega
    have hz_hi : z.natAbs ≤ (2 : ℤ) ^ (k + 1) := by
      have h1 : |(z : ℝ)| < (2 : ℝ) ^ (k + 1) + 1 / 2 := by
        have := abs_sub_abs_le_abs_sub (z : ℝ) (x / u)
        rw [abs_sub_comm] at this
        linarith
      have h3 : (z.natAbs : ℤ) < (2 : ℤ) ^ (k + 1) + 1 := by
        exact_mod_cast (show ((z.natAbs : ℤ) : ℝ) < (((2 : ℤ) ^ (k + 1) + 1 : ℤ) : ℝ) by
          cast_linarith [h1, hz_abs_eq])
      omega
    have hnear : |r - x| ≤ |(z : ℝ) * u - x| := h.2 _ (isBinFloat_intMultiple_of_range hz_lo hz_hi)
    have hzu : |(z : ℝ) * u - x| ≤ u / 2 := by
      have heq : (z : ℝ) * u - x = -((x / u - z) * u) := by
        field_simp
        ring
      rw [heq, abs_neg, abs_mul, abs_of_pos hu]
      nlinarith
    have hu2 : u / 2 = (2 : ℝ) ^ (-(k + 1 : ℤ)) * (2 : ℝ) ^ e := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ two_zpow_ne_zero,
        ← zpow_add₀ two_zpow_ne_zero]
      congr 1
      omega
    calc |r - x| ≤ u / 2 := hnear.trans hzu
      _ = (2 : ℝ) ^ (-(k + 1 : ℤ)) * (2 : ℝ) ^ e := hu2
      _ ≤ (2 : ℝ) ^ (-(k + 1 : ℤ)) * |x| := mul_le_mul_of_nonneg_left hlo (two_zpow_pos _).le

private theorem abs_ge_zpow_of_isNearestBinFloat {k : ℕ} {x r : ℝ} {a : ℤ}
    (hx : (2 : ℝ) ^ a ≤ |x|) (h : IsNearestBinFloat k x r) : (2 : ℝ) ^ a ≤ |r| := by
  by_contra hlt
  push Not at hlt
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx
    have hr_lt : r < (2 : ℝ) ^ a := (le_abs_self r).trans_lt hlt
    have h1 : |r - x| = x - r := by
      rw [abs_of_nonpos (by linarith)]
      ring
    have h2 : |(2 : ℝ) ^ a - x| = x - (2 : ℝ) ^ a := by
      rw [abs_of_nonpos (by linarith)]
      ring
    linarith [h.2 ((2 : ℝ) ^ a) (isBinFloat_zpow k a)]
  · rw [abs_of_neg hx0] at hx
    have hr_gt : -((2 : ℝ) ^ a) < r := by linarith [neg_le_abs r]
    have h1 : |r - x| = r - x := abs_of_nonneg (by linarith)
    have h2 : |-((2 : ℝ) ^ a) - x| = -((2 : ℝ) ^ a) - x := abs_of_nonneg (by linarith)
    linarith [h.2 (-((2 : ℝ) ^ a)) (isBinFloat_neg (isBinFloat_zpow k a))]

private theorem not_isBinFloat_between_consec {k : ℕ} {e q : ℤ} {y : ℝ}
    (hlo : (2 : ℤ) ^ k ≤ q) (hhi : q < (2 : ℤ) ^ (k + 1))
    (hy1 : (q : ℝ) * (2 : ℝ) ^ (e - k) < y)
    (hy2 : y < ((q + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (e - k)) : ¬ IsBinFloat k y := by
  intro hy
  have hu := two_zpow_pos (e - k)
  have h2k := zpow_eq_pow_mul_zpow k e
  have h2k1 := zpow_succ_eq_pow_mul_zpow k e
  have hqR : (2 : ℝ) ^ k ≤ (q : ℝ) := by exact_mod_cast hlo
  have hq1R : ((q + 1 : ℤ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hhi
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hy_pos : 0 < y := lt_of_le_of_lt (by nlinarith) hy1
  rcases hy with rfl | hnorm
  · linarith
  · have hy_lo : (2 : ℝ) ^ e ≤ |y| := by
      rw [abs_of_pos hy_pos, h2k]
      nlinarith
    have hy_hi : |y| < (2 : ℝ) ^ (e + 1) := by
      rw [abs_of_pos hy_pos, h2k1]
      nlinarith
    obtain ⟨z, rfl⟩ := (isNormalBinFloat_iff_isIntMultiple k hy_lo hy_hi).mp hnorm
    have h1 : q < z := by exact_mod_cast (show (q : ℝ) < (z : ℝ) by nlinarith)
    have h2 : z < q + 1 := by exact_mod_cast (show (z : ℝ) < ((q + 1 : ℤ) : ℝ) by nlinarith)
    omega

private theorem isNearestBinFloat_between_consec {k : ℕ} {e q : ℤ} {x : ℝ}
    (hlo : (2 : ℤ) ^ k ≤ q) (hhi : q < (2 : ℤ) ^ (k + 1))
    (hx1 : (q : ℝ) * (2 : ℝ) ^ (e - k) ≤ x) (hx2 : x ≤ ((q + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (e - k))
    {y : ℝ} (hy : IsBinFloat k y) :
    min |((q : ℝ) * (2 : ℝ) ^ (e - k)) - x| |(((q + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (e - k)) - x| ≤
      |y - x| := by
  by_cases hyl : y ≤ (q : ℝ) * (2 : ℝ) ^ (e - k)
  · refine (min_le_left _ _).trans ?_
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · by_cases hyu : ((q + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (e - k) ≤ y
    · refine (min_le_right _ _).trans ?_
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · exact absurd hy (not_isBinFloat_between_consec hlo hhi (not_le.mp hyl) (not_le.mp hyu))

private theorem hasEvenMantissa_pos_of_even {k : ℕ} (hk : 1 ≤ k) {e q : ℤ}
    (hlo : (2 : ℤ) ^ k ≤ q) (hhi : q ≤ (2 : ℤ) ^ (k + 1)) (heven : ∃ t : ℤ, q = 2 * t) :
    HasEvenMantissa k ((q : ℝ) * (2 : ℝ) ^ (e - k)) := by
  have hu := two_zpow_pos (e - k)
  rcases lt_or_eq_of_le hhi with hlt | rfl
  · rcases heven with ⟨t, rfl⟩
    have hq0 : (0 : ℝ) ≤ ((2 * t : ℤ) : ℝ) := by
      exact_mod_cast (le_trans (by positivity) hlo : (0 : ℤ) ≤ 2 * t)
    refine Or.inr ⟨e, t, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg (by nlinarith), zpow_eq_pow_mul_zpow k e]
      cast_nlinarith [hlo]
    · rw [abs_of_nonneg (by nlinarith), zpow_succ_eq_pow_mul_zpow k e]
      cast_nlinarith [hlt]
    · push_cast
      ring
  · have hpow1 : (((2 : ℤ) ^ (k + 1) : ℤ) : ℝ) * (2 : ℝ) ^ (e - k) = (2 : ℝ) ^ (e + 1) := by
      push_cast
      exact (zpow_succ_eq_pow_mul_zpow k e).symm
    have h2k : (2 : ℝ) * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    refine Or.inr ⟨e + 1, (2 : ℤ) ^ (k - 1), ?_, ?_, ?_⟩
    · rw [hpow1, abs_of_pos (two_zpow_pos _)]
    · rw [hpow1, abs_of_pos (two_zpow_pos _)]
      exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
    · rw [hpow1]
      push_cast
      rw [h2k, ← zpow_eq_pow_mul_zpow k (e + 1)]

private theorem not_hasEvenMantissa_pos_of_odd {k : ℕ} {e q : ℤ}
    (hlo : (2 : ℤ) ^ k ≤ q) (hhi : q < (2 : ℤ) ^ (k + 1)) (hodd : ¬ (2 : ℤ) ∣ q) :
    ¬ HasEvenMantissa k ((q : ℝ) * (2 : ℝ) ^ (e - k)) := by
  have hu := two_zpow_pos (e - k)
  have hq_pos : (0 : ℝ) < (q : ℝ) * (2 : ℝ) ^ (e - k) := by
    have : (0 : ℤ) < q := lt_of_lt_of_le (by positivity) hlo
    cast_nlinarith [this]
  rintro (h0 | ⟨e', z', he'_lo, he'_hi, hzeq⟩)
  · linarith
  · have hbin : (2 : ℝ) ^ e ≤ |(q : ℝ) * (2 : ℝ) ^ (e - k)| ∧
        |(q : ℝ) * (2 : ℝ) ^ (e - k)| < (2 : ℝ) ^ (e + 1) := by
      rw [abs_of_pos hq_pos, zpow_eq_pow_mul_zpow k e, zpow_succ_eq_pow_mul_zpow k e]
      exact ⟨by cast_nlinarith [hlo], by cast_nlinarith [hhi]⟩
    have he' : e' = e := binade_unique ⟨he'_lo, he'_hi⟩ hbin
    subst he'
    have hqeqR : (q : ℝ) = ((2 * z' : ℤ) : ℝ) :=
      mul_right_cancel₀ hu.ne' (by simpa only [Int.cast_mul, Int.cast_ofNat] using hzeq)
    have hqeqZ : q = 2 * z' := by exact_mod_cast hqeqR
    exact hodd ⟨z', hqeqZ⟩

private theorem hasEvenMantissa_neg {k : ℕ} {r : ℝ} (h : HasEvenMantissa k r) :
    HasEvenMantissa k (-r) := by
  rcases h with rfl | ⟨e, z, hlo, hhi, hreq⟩
  · exact Or.inl neg_zero
  · refine Or.inr ⟨e, -z, by rwa [abs_neg], by rwa [abs_neg], ?_⟩
    rw [hreq]
    push_cast
    ring

/-- Every nearest `k`-bit binary floating-point rounding function is monotone. -/
theorem isNearestBinFloat_monotone {k : ℕ} {roundFP : ℝ → ℝ}
    (hround : ∀ x, IsNearestBinFloat k x (roundFP x)) : Monotone roundFP := by
  intro x₁ x₂ hx
  by_contra hlt
  push Not at hlt
  have hx_lt : x₁ < x₂ := lt_of_le_of_ne hx fun h => by
    subst h
    exact lt_irrefl _ hlt
  have h1 : (roundFP x₁ - x₁) ^ 2 ≤ (roundFP x₂ - x₁) ^ 2 :=
    sq_le_sq.mpr ((hround x₁).2 (roundFP x₂) (hround x₂).1)
  have h2 : (roundFP x₂ - x₂) ^ 2 ≤ (roundFP x₁ - x₂) ^ 2 :=
    sq_le_sq.mpr ((hround x₂).2 (roundFP x₁) (hround x₁).1)
  nlinarith

/-- **Midpoint ties-to-even rounding rule**: if `q` is even with `2^k ≤ q < 2^{k + 1}`,
then banker's rounding of the midpoint `(q + 1 / 2) · 2^{e - k}` rounds down to `q · 2^{e - k}`. -/
theorem isBankersRound_midpoint_even {k : ℕ} {e q : ℤ} {r : ℝ}
    (hlo : (2 : ℤ) ^ k ≤ q) (hhi : q < (2 : ℤ) ^ (k + 1)) (heven : (2 : ℤ) ∣ q)
    (hbr : IsBankersRound k (((q : ℝ) + 1 / 2) * (2 : ℝ) ^ (e - k)) r) :
    r = (q : ℝ) * (2 : ℝ) ^ (e - k) := by
  have hhi1 : q + 1 < (2 : ℤ) ^ (k + 1) := by
    rcases heven with ⟨s, hs⟩
    rcases dvd_pow_self (2 : ℤ) (Nat.succ_ne_zero k) with ⟨t, ht⟩
    omega
  set u : ℝ := (2 : ℝ) ^ (e - k)
  set x : ℝ := ((q : ℝ) + 1 / 2) * u
  have hu : 0 < u := two_zpow_pos (e - k)
  have hlo_f : IsBinFloat k ((q : ℝ) * u) := isBinFloat_intMultiple_of_range (by omega) (by omega)
  have hx1 : (q : ℝ) * u ≤ x := by
    dsimp only [x]
    nlinarith
  have hx2 : x ≤ ((q + 1 : ℤ) : ℝ) * u := by
    dsimp only [x]
    cast_nlinarith
  have hdist_lo : |(q : ℝ) * u - x| = u / 2 := by
    have heq : (q : ℝ) * u - x = -(u / 2) := by
      dsimp only [x]
      ring
    rw [heq, abs_neg, abs_of_pos (by linarith)]
  have hdist_hi : |((q + 1 : ℤ) : ℝ) * u - x| = u / 2 := by
    have heq : ((q + 1 : ℤ) : ℝ) * u - x = u / 2 := by
      dsimp only [x]
      push_cast
      ring
    rw [heq, abs_of_pos (by linarith)]
  have hdist : |r - x| = u / 2 := by
    have hge := isNearestBinFloat_between_consec hlo hhi hx1 hx2 hbr.1.1
    rw [hdist_lo, hdist_hi, min_self] at hge
    linarith [hbr.1.2 _ hlo_f]
  rcases (abs_eq (by linarith : (0 : ℝ) ≤ u / 2)).mp hdist with h | h
  · exfalso
    have hr_eq : r = ((q + 1 : ℤ) : ℝ) * u := by
      dsimp only [x] at h
      cast_linarith [h]
    have hlo_near : IsNearestBinFloat k x ((q : ℝ) * u) :=
      ⟨hlo_f, fun y hy => by
        have := isNearestBinFloat_between_consec hlo hhi hx1 hx2 hy
        rwa [hdist_lo, hdist_hi, min_self, ← hdist_lo] at this⟩
    have hne : (q : ℝ) * u ≠ r := by
      rw [hr_eq]
      cast_nlinarith
    have hev := hbr.2 _ hlo_near hne
    rw [hr_eq] at hev
    have hodd : ¬ (2 : ℤ) ∣ q + 1 := fun ⟨t, ht⟩ => by
      rcases heven with ⟨s, hs⟩
      omega
    exact not_hasEvenMantissa_pos_of_odd (by omega) hhi1 hodd hev
  · dsimp only [x] at h
    linarith

/-- **Strict upper-half nearest-float rule**: if `2^k ≤ q < 2^{k + 1}` and `1 / 2 < θ ≤ 1`, then
every nearest `k`-bit float to `(q + θ) · 2^{e - k}` equals `(q + 1) · 2^{e - k}`. -/
theorem isNearestBinFloat_upper_half {k : ℕ} {e q : ℤ} {θ r : ℝ}
    (hlo : (2 : ℤ) ^ k ≤ q) (hhi : q < (2 : ℤ) ^ (k + 1)) (hθ1 : 1 / 2 < θ) (hθ2 : θ ≤ 1)
    (hr : IsNearestBinFloat k (((q : ℝ) + θ) * (2 : ℝ) ^ (e - k)) r) :
    r = ((q + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (e - k) := by
  set u : ℝ := (2 : ℝ) ^ (e - k)
  set x : ℝ := ((q : ℝ) + θ) * u
  have hu : 0 < u := two_zpow_pos (e - k)
  have hhi_f : IsBinFloat k (((q + 1 : ℤ) : ℝ) * u) :=
    isBinFloat_intMultiple_of_range (by omega) (by omega)
  have hx1 : (q : ℝ) * u ≤ x := by
    dsimp only [x]
    nlinarith
  have hx2 : x ≤ ((q + 1 : ℤ) : ℝ) * u := by
    dsimp only [x]
    cast_nlinarith
  have hdist_lo : |(q : ℝ) * u - x| = θ * u := by
    have heq : (q : ℝ) * u - x = -(θ * u) := by
      dsimp only [x]
      ring
    rw [heq, abs_neg, abs_of_pos (by nlinarith)]
  have hdist_hi : |((q + 1 : ℤ) : ℝ) * u - x| = (1 - θ) * u := by
    have heq : ((q + 1 : ℤ) : ℝ) * u - x = (1 - θ) * u := by
      dsimp only [x]
      push_cast
      ring
    rw [heq, abs_of_nonneg (by nlinarith)]
  have hdist : |r - x| = (1 - θ) * u := by
    have hge := isNearestBinFloat_between_consec hlo hhi hx1 hx2 hr.1
    rw [hdist_lo, hdist_hi, min_eq_right (by nlinarith)] at hge
    linarith [hr.2 _ hhi_f]
  rcases (abs_eq (by nlinarith : (0 : ℝ) ≤ (1 - θ) * u)).mp hdist with h | h
  · dsimp only [x] at h
    cast_linarith [h]
  · dsimp only [x] at h
    rcases eq_or_lt_of_le hθ2 with rfl | hθ_lt
    · cast_linarith [h]
    · exfalso
      have hgt : (q : ℝ) * u < r := by nlinarith
      have hlt : r < ((q + 1 : ℤ) : ℝ) * u := by cast_nlinarith [h, hθ_lt]
      exact not_isBinFloat_between_consec hlo hhi hgt hlt hr.1

private theorem unique_nearest_of_closer {k : ℕ} {e q : ℤ} {x a b r' : ℝ}
    (hlo : (2 : ℤ) ^ k ≤ q) (hhi : q < (2 : ℤ) ^ (k + 1))
    (hab : (a = (q : ℝ) * (2 : ℝ) ^ (e - k) ∧ b = ((q + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (e - k)) ∨
      (b = (q : ℝ) * (2 : ℝ) ^ (e - k) ∧ a = ((q + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (e - k)))
    (hx1 : (q : ℝ) * (2 : ℝ) ^ (e - k) ≤ x) (hx2 : x ≤ ((q + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (e - k))
    (ha_f : IsBinFloat k a) (hlt : |a - x| < |b - x|)
    (hr' : IsNearestBinFloat k x r') : r' = a := by
  by_contra hne
  have hmin := isNearestBinFloat_between_consec hlo hhi hx1 hx2 hr'.1
  have hdist : |r' - x| = |a - x| := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_antisymm (hr'.2 _ ha_f) (min_eq_left hlt.le ▸ hmin)
    · exact le_antisymm (hr'.2 _ ha_f) (min_eq_right hlt.le ▸ hmin)
  rcases abs_eq_abs.mp hdist with h | h
  · exact hne (by linarith)
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at hlt
      exact not_isBinFloat_between_consec hlo hhi (lt_of_le_of_ne (by linarith) (Ne.symm hne))
        (by linarith) hr'.1
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at hlt
      exact not_isBinFloat_between_consec hlo hhi (by linarith)
        (lt_of_le_of_ne (by linarith) hne) hr'.1

private theorem exists_bankersRound_pos {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    ∃ r, IsBankersRound k x r := by
  obtain ⟨e, hlo, hhi⟩ := exists_binade hx.ne'
  rw [abs_of_pos hx] at hlo hhi
  set u : ℝ := (2 : ℝ) ^ (e - k)
  have hu : 0 < u := two_zpow_pos (e - k)
  set q : ℤ := ⌊x / u⌋
  have hq_le : (q : ℝ) * u ≤ x := (le_div_iff₀ hu).mp (Int.floor_le (x / u))
  have hx_lt : x < ((q + 1 : ℤ) : ℝ) * u := by
    push_cast
    exact (div_lt_iff₀ hu).mp (Int.lt_floor_add_one (x / u))
  have hq_lo : (2 : ℤ) ^ k ≤ q := by
    have h1 : (2 : ℝ) ^ k ≤ x / u := by
      rw [le_div_iff₀ hu, ← zpow_eq_pow_mul_zpow k e]
      exact hlo
    exact Int.le_floor.mpr (by exact_mod_cast h1)
  have hq_hi : q < (2 : ℤ) ^ (k + 1) := by
    have h1 : x / u < (2 : ℝ) ^ (k + 1) := by
      rw [div_lt_iff₀ hu, ← zpow_succ_eq_pow_mul_zpow k e]
      exact hhi
    exact_mod_cast ((Int.floor_le (x / u)).trans_lt h1)
  set lo : ℝ := (q : ℝ) * u
  set hi : ℝ := ((q + 1 : ℤ) : ℝ) * u
  have hlo_f : IsBinFloat k lo := isBinFloat_intMultiple_of_range (by omega) (by omega)
  have hhi_f : IsBinFloat k hi := isBinFloat_intMultiple_of_range (by omega) (by omega)
  have hmin : ∀ y, IsBinFloat k y → min |lo - x| |hi - x| ≤ |y - x| := fun y hy =>
    isNearestBinFloat_between_consec hq_lo hq_hi hq_le hx_lt.le hy
  rcases lt_trichotomy |lo - x| |hi - x| with hlt | heq | hgt
  · exact ⟨lo, ⟨hlo_f, fun y hy => min_eq_left hlt.le ▸ hmin y hy⟩, fun r' hr' hne =>
      absurd (unique_nearest_of_closer hq_lo hq_hi (Or.inl ⟨rfl, rfl⟩) hq_le hx_lt.le hlo_f hlt hr')
        hne⟩
  · rcases Int.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨lo, ⟨hlo_f, fun y hy => min_eq_left heq.le ▸ hmin y hy⟩, fun _ _ _ =>
        hasEvenMantissa_pos_of_even hk hq_lo hq_hi.le ⟨t, by omega⟩⟩
    · exact ⟨hi, ⟨hhi_f, fun y hy => min_eq_right heq.ge ▸ hmin y hy⟩, fun _ _ _ =>
        hasEvenMantissa_pos_of_even hk (by omega) (by omega) ⟨t + 1, by omega⟩⟩
  · exact ⟨hi, ⟨hhi_f, fun y hy => min_eq_right hgt.le ▸ hmin y hy⟩, fun r' hr' hne =>
      absurd (unique_nearest_of_closer hq_lo hq_hi (Or.inr ⟨rfl, rfl⟩) hq_le hx_lt.le hhi_f hgt hr')
        hne⟩

/-- **Existence of banker's rounding**: for every mantissa precision `k ≥ 1`, there exists a total
function `bround : ℝ → ℝ` satisfying `IsBankersRound k x (bround x)` at every real number `x`. -/
theorem exists_bankersRound {k : ℕ} (hk : 1 ≤ k) :
    ∃ bround : ℝ → ℝ, ∀ x : ℝ, IsBankersRound k x (bround x) := by
  classical
  have hex : ∀ x : ℝ, ∃ r, IsBankersRound k x r := fun x => by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · obtain ⟨r, hr1, hr2⟩ := exists_bankersRound_pos hk (neg_pos.mpr hx)
      refine ⟨-r, by simpa using isNearestBinFloat_neg hr1, fun r' hr' hne => ?_⟩
      exact hasEvenMantissa_neg (hr2 (-r') (isNearestBinFloat_neg hr') fun h => hne (by linarith))
    · exact ⟨0, ⟨Or.inl rfl, fun y _ => by simp⟩, fun _ _ _ => Or.inl rfl⟩
    · exact exists_bankersRound_pos hk hx
  exact ⟨fun x => (hex x).choose, fun x => (hex x).choose_spec⟩

end BinFloat

section PrecisionAttack

private theorem fpAdd_isIntMultiple_half_ulp_pos {k : ℕ} {x y r : ℝ} {e : ℤ}
    (hx : IsBinFloat k x) (hy : IsBinFloat k y)
    (hx_pos : 0 < x) (hlo : (2 : ℝ) ^ e ≤ x) (hhi : x < (2 : ℝ) ^ (e + 1))
    (hr : IsNearestBinFloat k (x + y) r) :
    IsIntMultiple ((2 : ℝ) ^ (e - k - 1)) r := by
  have hx_abs_lo : (2 : ℝ) ^ e ≤ |x| := by rwa [abs_of_pos hx_pos]
  have hx_abs_hi : |x| < (2 : ℝ) ^ (e + 1) := by rwa [abs_of_pos hx_pos]
  by_cases hsum : (2 : ℝ) ^ (e - 1) ≤ |x + y|
  · have hr_ge : (2 : ℝ) ^ (e - 1) ≤ |r| := abs_ge_zpow_of_isNearestBinFloat hsum hr
    have hr_ne : r ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hr_ge
      linarith [two_zpow_pos (e - 1)]
    obtain ⟨er, her_lo, her_hi⟩ := exists_binade hr_ne
    have her_ge : e - 1 ≤ er := by
      have hlt : e - 1 < er + 1 :=
        (zpow_lt_zpow_iff_right₀ (a := (2 : ℝ)) (by norm_num)).mp (hr_ge.trans_lt her_hi)
      omega
    rcases hr.1 with rfl | hr_norm
    · exact absurd rfl hr_ne
    · exact isIntMultiple_zpow_of_le (by omega)
        ((isNormalBinFloat_iff_isIntMultiple k her_lo her_hi).mp hr_norm)
  · push Not at hsum
    have hy_lt : y < -((2 : ℝ) ^ (e - 1)) := by
      have hpow : (2 : ℝ) ^ e = 2 * (2 : ℝ) ^ (e - 1) := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, zpow_add_one₀ two_zpow_ne_zero]
        ring
      linarith [(le_abs_self (x + y)).trans_lt hsum]
    have hy_abs : (2 : ℝ) ^ (e - 1) < |y| := by
      rw [abs_of_neg (by linarith [two_zpow_pos (e - 1)])]
      linarith
    have hy_ne : y ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hy_abs
      linarith [two_zpow_pos (e - 1)]
    obtain ⟨ey, hey_lo, hey_hi⟩ := exists_binade hy_ne
    have hey_ge : e - 1 ≤ ey := by
      have hlt : e - 1 < ey + 1 :=
        (zpow_lt_zpow_iff_right₀ (a := (2 : ℝ)) (by norm_num)).mp (hy_abs.trans hey_hi)
      omega
    rcases hx with rfl | hx_norm
    · linarith
    rcases hy with rfl | hy_norm
    · exact absurd rfl hy_ne
    have hxy_mult : IsIntMultiple ((2 : ℝ) ^ (e - k - 1)) (x + y) :=
      isIntMultiple_add
        (isIntMultiple_zpow_of_le (by omega)
          ((isNormalBinFloat_iff_isIntMultiple k hx_abs_lo hx_abs_hi).mp hx_norm))
        (isIntMultiple_zpow_of_le (by omega)
          ((isNormalBinFloat_iff_isIntMultiple k hey_lo hey_hi).mp hy_norm))
    have hxy_float : IsBinFloat k (x + y) := by
      by_cases h0 : x + y = 0
      · exact Or.inl h0
      · obtain ⟨es, hes_lo, hes_hi⟩ := exists_binade h0
        have hes_le : es ≤ e - 2 := by
          have hlt : es < e - 1 :=
            (zpow_lt_zpow_iff_right₀ (a := (2 : ℝ)) (by norm_num)).mp (hes_lo.trans_lt hsum)
          omega
        exact Or.inr ((isNormalBinFloat_iff_isIntMultiple k hes_lo hes_hi).mpr
          (isIntMultiple_zpow_of_le (by omega) hxy_mult))
    rwa [isNearestBinFloat_eq_self hxy_float hr]

/-- **Floating-point addition granularity** [HaneyDesfontainesHartmanShresthaHay2022, Appendix A,
Theorem 2, p. 10]: for any `k`-bit binary floats `x` and `y` with `x` in binade `[2^e, 2^{e+1})`
(so `ulp(x) = 2^{e - k}`), every nearest-float sum `r` of `x + y` is an integer multiple of
`ulp(x) / 2 = 2^{e - k - 1}`. -/
theorem fpAdd_isIntMultiple_half_ulp {k : ℕ} {x y r : ℝ} {e : ℤ}
    (hx : IsBinFloat k x) (hy : IsBinFloat k y)
    (hlo : (2 : ℝ) ^ e ≤ |x|) (hhi : |x| < (2 : ℝ) ^ (e + 1))
    (hr : IsNearestBinFloat k (x + y) r) :
    IsIntMultiple ((2 : ℝ) ^ (e - k - 1)) r := by
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hlo
    linarith [two_zpow_pos e]
  rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
  · have hr_neg : IsNearestBinFloat k (-x + -y) (-r) := by
      rw [show -x + -y = -(x + y) by ring]
      exact isNearestBinFloat_neg hr
    have hneg := fpAdd_isIntMultiple_half_ulp_pos (isBinFloat_neg hx) (isBinFloat_neg hy)
      (neg_pos.mpr hx_neg) (by rwa [abs_of_neg hx_neg] at hlo)
      (by rwa [abs_of_neg hx_neg] at hhi) hr_neg
    simpa using isIntMultiple_neg hneg
  · exact fpAdd_isIntMultiple_half_ulp_pos hx hy hx_pos
      (by rwa [abs_of_pos hx_pos] at hlo) (by rwa [abs_of_pos hx_pos] at hhi) hr

/-- **Precision-based attack on floating-point additive noise**
[HaneyDesfontainesHartmanShresthaHay2022, §2, p. 3 & Appendix A, p. 10]: if `roundFP` rounds to a
nearest `k`-bit binary float, `q x = 0` and `q y = 1` on adjacent datasets `x, y`, and `N` is a
floating-point noise distribution supported on `IsBinFloat k`, then `u ↦ N.map (fun r => roundFP
(q u + r))` fails `(ε, δ)`-differential privacy for every `ε : ℝ` whenever
`δ < Pr[N ∉ 2^{-(k + 1)} ℤ]`. -/
theorem not_differentiallyPrivate_fpAddNoise_of_not_intMultiple {D : Type*} {Adj : D → D → Prop}
    {k : ℕ} {roundFP : ℝ → ℝ} (hround : ∀ z, IsNearestBinFloat k z (roundFP z))
    {q : D → ℝ} {x y : D} (hxy : Adj x y) (hx : q x = 0) (hy : q y = 1)
    {N : PMF ℝ} (hsupp : ∀ r ∈ N.support, IsBinFloat k r)
    (ε : ℝ) {δ : ℝ≥0∞}
    (hδ : δ < N.toOuterMeasure {r : ℝ | ¬ IsIntMultiple ((2 : ℝ) ^ (-(k + 1 : ℤ))) r}) :
    ¬ DifferentiallyPrivate Adj (fun u => N.map (fun r => roundFP (q u + r))) ε δ := by
  intro hdp
  set S : Set ℝ := {r : ℝ | ¬ IsIntMultiple ((2 : ℝ) ^ (-(k + 1 : ℤ))) r}
  have hMx : (N.map (fun r => roundFP (q x + r))).toOuterMeasure S = N.toOuterMeasure S := by
    classical
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun r => ?_
    by_cases hr : r ∈ N.support
    · have hfix : roundFP (q x + r) = r := by
        rw [hx, zero_add]
        exact isNearestBinFloat_eq_self (hsupp r hr) (hround r)
      by_cases hS : r ∈ S <;> simp [hfix, hS]
    · have h0 : N r = 0 := not_not.mp (mt (PMF.mem_support_iff N r).mpr hr)
      rw [Set.indicator_apply, Set.indicator_apply, h0, ite_self, ite_self]
  have hMy : (N.map (fun r => roundFP (q y + r))).toOuterMeasure S = 0 := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_eq_zero_iff.mpr fun r => ?_
    by_cases hr : r ∈ N.support
    · have hmult : IsIntMultiple ((2 : ℝ) ^ (-(k + 1 : ℤ))) (roundFP (q y + r)) := by
        rw [hy]
        have h1 : IsBinFloat k (1 : ℝ) := by simpa using isBinFloat_zpow k 0
        have hm := fpAdd_isIntMultiple_half_ulp (e := 0) h1 (hsupp r hr)
          (by norm_num) (by norm_num) (hround (1 + r))
        rwa [show (0 : ℤ) - (k : ℤ) - 1 = -(k + 1 : ℤ) by omega] at hm
      refine Set.indicator_of_notMem ?_ _
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, not_not]
      exact hmult
    · have h0 : N r = 0 := not_not.mp (mt (PMF.mem_support_iff N r).mpr hr)
      simp [h0]
  have hbound := hdp hxy S
  rw [hMx, hMy, mul_zero, zero_add] at hbound
  exact not_lt_of_ge hbound hδ

/-- **Pure-DP impossibility under floating-point precision attacks**: if `N` assigns positive mass
to any `k`-bit float that is not an integer multiple of `2^{-(k + 1)}`, then floating-point
additive noise fails `(ε, 0)`-differential privacy for every `ε : ℝ`. -/
theorem not_differentiallyPrivate_zero_fpAddNoise {D : Type*} {Adj : D → D → Prop}
    {k : ℕ} {roundFP : ℝ → ℝ} (hround : ∀ z, IsNearestBinFloat k z (roundFP z))
    {q : D → ℝ} {x y : D} (hxy : Adj x y) (hx : q x = 0) (hy : q y = 1)
    {N : PMF ℝ} (hsupp : ∀ r ∈ N.support, IsBinFloat k r)
    {r₀ : ℝ} (hr₀ : r₀ ∈ N.support) (hnot : ¬ IsIntMultiple ((2 : ℝ) ^ (-(k + 1 : ℤ))) r₀)
    (ε : ℝ) :
    ¬ DifferentiallyPrivate Adj (fun u => N.map (fun r => roundFP (q u + r))) ε 0 := by
  refine not_differentiallyPrivate_fpAddNoise_of_not_intMultiple hround hxy hx hy hsupp ε ?_
  have hpos : 0 < N r₀ := pos_iff_ne_zero.mpr ((PMF.mem_support_iff N r₀).mp hr₀)
  calc (0 : ℝ≥0∞) < N r₀ := hpos
    _ = N.toOuterMeasure {r₀} := by rw [PMF.toOuterMeasure_apply_singleton]
    _ ≤ N.toOuterMeasure {r : ℝ | ¬ IsIntMultiple ((2 : ℝ) ^ (-(k + 1 : ℤ))) r} :=
        OuterMeasure.mono _ (Set.singleton_subset_iff.mpr hnot)

end PrecisionAttack

section FloatSummation

/-- Iterative left-to-right floating-point summation starting from `0`
[CasacubertaShoemateVadhanWagaman2022, Figure 1, p. 7]: `the_sum = 0; for x in l: the_sum =
roundFP (the_sum + x)`. -/
@[expose] def fpIterSum (roundFP : ℝ → ℝ) (l : List ℝ) : ℝ :=
  l.foldl (fun acc x => roundFP (acc + x)) 0

/-- Iterative floating-point sum of a fixed-length vector `u : Fin n → ℝ`. -/
@[expose] def fpSum (roundFP : ℝ → ℝ) {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  fpIterSum roundFP (List.ofFn u)

private theorem fpIterSum_append_singleton (roundFP : ℝ → ℝ) (l : List ℝ) (x : ℝ) :
    fpIterSum roundFP (l ++ [x]) = roundFP (fpIterSum roundFP l + x) := by
  simp [fpIterSum, List.foldl_append]

/-- If `roundFP` rounds to a nearest `k`-bit binary float and every prefix sum of `l` is a `k`-bit
binary float, then iterative floating-point summation computes the exact sum `l.sum`. -/
theorem fpIterSum_eq_sum_of_isBinFloat {k : ℕ} {roundFP : ℝ → ℝ}
    (hround : ∀ x, IsNearestBinFloat k x (roundFP x)) :
    ∀ l : List ℝ, (∀ m ≤ l.length, IsBinFloat k (l.take m).sum) →
      fpIterSum roundFP l = l.sum := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _
    simp [fpIterSum]
  | append_singleton l a ih =>
    intro hpref
    have hsub : ∀ m ≤ l.length, IsBinFloat k (l.take m).sum := fun m hm => by
      have hm' : m ≤ (l ++ [a]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      simpa [List.take_append_of_le_length hm] using hpref m hm'
    rw [fpIterSum_append_singleton, ih hsub, List.sum_append, List.sum_singleton]
    have htot := hpref (l ++ [a]).length le_rfl
    rw [List.take_length, List.sum_append, List.sum_singleton] at htot
    exact isNearestBinFloat_eq_self htot (hround _)

private theorem blowup_mul_isBinFloat {k j : ℕ} {m : ℤ} (hj : 1 < j) (hjk : 2 * j < k + 1)
    {t : ℕ} (ht : t ≤ 2 ^ j) :
    IsBinFloat k ((t : ℝ) * ((1 + (2 : ℝ) ^ ((j : ℤ) - (k + 1))) * (2 : ℝ) ^ m)) := by
  set L : ℝ := (1 + (2 : ℝ) ^ ((j : ℤ) - (k + 1))) * (2 : ℝ) ^ m
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · exact Or.inl (by simp)
  · rcases lt_or_eq_of_le ht with hlt | rfl
    · have hpos : (0 : ℝ) < (t : ℝ) * L := mul_pos (by positivity) (by positivity)
      obtain ⟨e, hlo, hhi⟩ := exists_binade hpos.ne'
      have hlt_pow : (t : ℝ) * L < (2 : ℝ) ^ (m + j) := by
        have ht1 : (t : ℝ) ≤ (2 : ℝ) ^ j - 1 := by cast_linarith [hlt]
        have h2jk : (2 : ℝ) ^ j * (2 : ℝ) ^ ((j : ℤ) - (k + 1)) < 1 :=
          (two_pow_mul_zpow (c := (2 * j : ℤ) - (k + 1)) (by omega)).trans_lt
            ((zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)).trans_eq (zpow_zero 2))
        have hlt1 : (t : ℝ) * (1 + (2 : ℝ) ^ ((j : ℤ) - (k + 1))) < (2 : ℝ) ^ j := by
          nlinarith [two_zpow_pos ((j : ℤ) - (k + 1))]
        rw [← mul_assoc]
        exact (mul_lt_mul_of_pos_right hlt1 (two_zpow_pos m)).trans_eq (two_pow_mul_zpow (by omega))
      have he_lt : e < m + j :=
        (zpow_lt_zpow_iff_right₀ (a := (2 : ℝ)) (by norm_num)).mp
          (hlo.trans_lt (by rwa [abs_of_pos hpos]))
      have hmul : IsIntMultiple ((2 : ℝ) ^ (m + j - (k + 1))) ((t : ℝ) * L) := by
        refine ⟨(t : ℤ) * ((2 : ℤ) ^ (k + 1 - j) + 1), ?_⟩
        dsimp only [L]
        push_cast
        linear_combination (t : ℝ) *
          (-two_pow_mul_zpow (a := k + 1 - j) (b := m + j - (k + 1)) (c := m) (by omega) +
            two_zpow_mul_zpow (a := (j : ℤ) - (k + 1)) (b := m) (c := m + j - (k + 1)) (by omega))
      exact Or.inr ((isNormalBinFloat_iff_isIntMultiple k hlo hhi).mpr
        (isIntMultiple_zpow_of_le (by omega) hmul))
    · refine Or.inr ⟨false, m + j, 2 ^ (j - 1), Nat.pow_lt_pow_right (by norm_num) (by omega), ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.cast_pow, Nat.cast_ofNat, L]
      rw [two_pow_mul_zpow (a := j - 1) (b := -(k : ℤ)) (c := (j : ℤ) - (k + 1)) (by omega),
        mul_left_comm, two_pow_mul_zpow (a := j) (b := m) (c := m + j) (by omega)]

private theorem blowup_q_bounds {k j : ℕ} (hj : 1 < j) (hjk : 2 * j < k + 1) :
    let q : ℤ := (2 : ℤ) ^ k + (2 : ℤ) ^ (j - 1) + (2 : ℤ) ^ (k - j)
    (2 : ℤ) ^ k ≤ q ∧ q < (2 : ℤ) ^ (k + 1) ∧ (2 : ℤ) ∣ q := by
  intro q
  have h1 : (2 : ℤ) ^ (j - 1) ≤ (2 : ℤ) ^ (k - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℤ) ^ (k - j) ≤ (2 : ℤ) ^ (k - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : 2 * (2 : ℤ) ^ (k - 2) < (2 : ℤ) ^ k := by
    have hk : k = (k - 2) + 2 := by omega
    conv_rhs => rw [hk, pow_add]
    have : (0 : ℤ) < (2 : ℤ) ^ (k - 2) := by positivity
    omega
  have h4 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by
    rw [pow_succ]
    ring
  have hq_nn : (0 : ℤ) ≤ (2 : ℤ) ^ (j - 1) + (2 : ℤ) ^ (k - j) := by positivity
  refine ⟨by omega, by omega, dvd_add (dvd_add (dvd_pow_self 2 (by omega))
    (dvd_pow_self 2 (by omega))) (dvd_pow_self 2 (by omega))⟩

private theorem blowup_L_sum_eq {k j : ℕ} {m : ℤ} (hj : 1 < j) (hjk : 2 * j < k + 1) :
    let L : ℝ := (1 + (2 : ℝ) ^ ((j : ℤ) - (k + 1))) * (2 : ℝ) ^ m
    let q : ℤ := (2 : ℤ) ^ k + (2 : ℤ) ^ (j - 1) + (2 : ℤ) ^ (k - j)
    let u : ℝ := (2 : ℝ) ^ (m + j - k)
    (2 : ℝ) ^ j * L + L = ((q : ℝ) + 1 / 2) * u := by
  intro L q u
  have hp1 : (2 : ℝ) ^ k * u = (2 : ℝ) ^ j * (2 : ℝ) ^ m := by
    rw [two_pow_mul_zpow (c := m + j) (by omega), two_pow_mul_zpow (c := m + j) (by omega)]
  have hp2 : (2 : ℝ) ^ (j - 1) * u =
      (2 : ℝ) ^ j * (2 : ℝ) ^ ((j : ℤ) - (k + 1)) * (2 : ℝ) ^ m := by
    rw [two_pow_mul_zpow (c := m + 2 * j - k - 1) (by omega),
      two_pow_mul_zpow (c := 2 * j - k - 1) (by omega),
      two_zpow_mul_zpow (c := m + 2 * j - k - 1) (by omega)]
  have hp3 := two_pow_mul_zpow (a := k - j) (b := m + j - k) (c := m) (by omega)
  have hp4 : (1 / 2 : ℝ) * u = (2 : ℝ) ^ ((j : ℤ) - (k + 1)) * (2 : ℝ) ^ m := by
    rw [one_div, ← zpow_neg_one, two_zpow_mul_zpow (c := m + j - k - 1) (by omega),
      two_zpow_mul_zpow (c := m + j - k - 1) (by omega)]
  dsimp only [L, q]
  cast_linarith [hp1, hp2, hp3, hp4]

/-- **Rounding-based sensitivity blow-up on floating-point bounded sum**
[CasacubertaShoemateVadhanWagaman2022, Theorem 5.12 & Remark 5.15, pp. 43–45]: for any mantissa
precision `k`, any `1 < j` with `2 j < k + 1`, any exponent `m : ℤ`, and any banker's rounding
function `bround`, with `n = 2^j + 1`, `L = (1 + 2^{j - (k + 1)}) · 2^m`, and `U = L + 2^{m - k}`,
there exist Hamming-adjacent `[L, U]`-bounded normal `k`-bit float datasets `u, v : Fin n → ℝ`
(`hammingDist u v = 1`) whose iterative floating-point sum and idealized compensated sum
`bround (∑ i, ·)` both differ by `2^{j + m - k} = (n - 1) · (U - L)`, blowing up the idealized
sensitivity `U - L` by a factor of `n - 1`. -/
theorem exists_fpSum_sensitivity_blowup {k j : ℕ} {m : ℤ} {bround : ℝ → ℝ}
    (hb : ∀ x, IsBankersRound k x (bround x)) (hj : 1 < j) (hjk : 2 * j < k + 1) :
    let n : ℕ := 2 ^ j + 1
    let L : ℝ := (1 + (2 : ℝ) ^ ((j : ℤ) - (k + 1))) * (2 : ℝ) ^ m
    let U : ℝ := L + (2 : ℝ) ^ (m - k)
    ∃ u v : Fin n → ℝ,
      (∀ i, IsNormalBinFloat k (u i) ∧ L ≤ u i ∧ u i ≤ U) ∧
      (∀ i, IsNormalBinFloat k (v i) ∧ L ≤ v i ∧ v i ≤ U) ∧
      hammingDist u v = 1 ∧
      |fpSum bround u - fpSum bround v| = (2 : ℝ) ^ ((j : ℤ) + m - k) ∧
      |fpSum bround u - fpSum bround v| = ((n : ℝ) - 1) * (U - L) ∧
      |bround (∑ i, u i) - bround (∑ i, v i)| = ((n : ℝ) - 1) * (U - L) := by
  intro n L U
  let u : Fin n → ℝ := fun i => if i.val < 2 ^ j then L else U
  let v : Fin n → ℝ := fun _ => L
  have hp_j := two_pow_mul_zpow (a := j - 1) (b := -(k : ℤ)) (c := (j : ℤ) - (k + 1)) (by omega)
  have hL_norm : IsNormalBinFloat k L :=
    ⟨false, m, 2 ^ (j - 1), Nat.pow_lt_pow_right (by norm_num) (by omega), by
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.cast_pow, Nat.cast_ofNat, L, hp_j]⟩
  have hU_norm : IsNormalBinFloat k U := by
    have h1 : 2 ^ (j - 1) < 2 ^ (k - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2 : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    refine ⟨false, m, 2 ^ (j - 1) + 1, by linarith [Nat.one_le_pow (k - 1) 2 (by norm_num)], by
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, U, L, Nat.cast_add, Nat.cast_one,
        Nat.cast_pow, Nat.cast_ofNat]
      linear_combination -((2 : ℝ) ^ m * hp_j +
        two_zpow_mul_zpow (a := -(k : ℤ)) (b := m) (c := m - k) (by omega))⟩
  have hLU : L < U := lt_add_of_pos_right L (two_zpow_pos (m - k))
  have hpref : fpIterSum bround (List.replicate (2 ^ j) L) = (2 : ℝ) ^ j * L := by
    simpa [List.sum_replicate, nsmul_eq_mul] using
      fpIterSum_eq_sum_of_isBinFloat (fun x => (hb x).1) (List.replicate (2 ^ j) L) fun t ht => by
        rw [List.take_replicate, List.sum_replicate, nsmul_eq_mul, min_eq_left (by simpa using ht)]
        exact blowup_mul_isBinFloat hj hjk (by simpa using ht)
  have hfp_of : ∀ (w : Fin n → ℝ) (a : ℝ), (∀ i : Fin n, w i = if i.val < 2 ^ j then L else a) →
      fpSum bround w = bround ((2 : ℝ) ^ j * L + a) ∧ ∑ i, w i = (2 : ℝ) ^ j * L + a := by
    intro w a hw
    have hlist : List.ofFn w = List.replicate (2 ^ j) L ++ [a] :=
      List.ext_getElem (by simp [n]) fun i _ _ => by
        simp only [List.getElem_ofFn, hw, List.getElem_append, List.length_replicate,
          List.getElem_replicate, List.getElem_singleton]
        split_ifs <;> rfl
    exact ⟨by rw [fpSum, hlist, fpIterSum_append_singleton, hpref], by
      rw [← List.sum_ofFn, hlist]
      simp [nsmul_eq_mul]⟩
  obtain ⟨hfp_v, hsum_v⟩ := hfp_of v L fun i => by simp [v]
  obtain ⟨hfp_u, hsum_u⟩ := hfp_of u U fun _ => rfl
  obtain ⟨hq_lo, hq_lt, heven_q⟩ := blowup_q_bounds hj hjk
  set q : ℤ := (2 : ℤ) ^ k + (2 : ℤ) ^ (j - 1) + (2 : ℤ) ^ (k - j)
  have hbr_L : bround ((2 : ℝ) ^ j * L + L) = (q : ℝ) * (2 : ℝ) ^ (m + j - k) := by
    rw [blowup_L_sum_eq hj hjk]
    exact isBankersRound_midpoint_even hq_lo hq_lt heven_q (hb _)
  have hbr_U : bround ((2 : ℝ) ^ j * L + U) = ((q + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (m + j - k) := by
    rw [show (2 : ℝ) ^ j * L + U = ((q : ℝ) + (1 / 2 + (2 : ℝ) ^ (-(j : ℤ)))) *
        (2 : ℝ) ^ (m + j - k) by
      dsimp only [U]
      linear_combination blowup_L_sum_eq (m := m) hj hjk -
        two_zpow_mul_zpow (a := -(j : ℤ)) (b := m + j - k) (c := m - k) (by omega)]
    exact isNearestBinFloat_upper_half (θ := 1 / 2 + (2 : ℝ) ^ (-(j : ℤ))) hq_lo hq_lt
      (by linarith [two_zpow_pos (-(j : ℤ))])
      (by linarith [(zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by omega : -(j : ℤ) ≤ -2)).trans_eq (by norm_num : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4)])
      (hb _).1
  have hdiff : |fpSum bround u - fpSum bround v| = (2 : ℝ) ^ ((j : ℤ) + m - k) := by
    rw [hfp_u, hfp_v, hbr_U, hbr_L, show m + (j : ℤ) - k = (j : ℤ) + m - k by omega, ← sub_mul,
      ← Int.cast_sub, add_sub_cancel_left, Int.cast_one, one_mul, abs_of_pos (two_zpow_pos _)]
  have hscale : (2 : ℝ) ^ ((j : ℤ) + m - k) = ((n : ℝ) - 1) * (U - L) := by
    rw [show U - L = (2 : ℝ) ^ (m - k) by simp [U], show (n : ℝ) - 1 = (2 : ℝ) ^ j by simp [n],
      two_pow_mul_zpow (a := j) (b := m - k) (c := (j : ℤ) + m - k) (by omega)]
  refine ⟨u, v, fun i => if hi : i.val < 2 ^ j then by simp [u, hi, hL_norm, hLU.le]
      else by simp [u, hi, hU_norm, hLU.le],
    fun _ => ⟨hL_norm, le_rfl, hLU.le⟩,
    Finset.card_eq_one.mpr ⟨Fin.last (2 ^ j), Finset.ext fun i => ?_⟩,
    hdiff, hdiff.trans hscale, hsum_u ▸ hsum_v ▸ hfp_u ▸ hfp_v ▸ hdiff.trans hscale⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, u, v]
  refine ⟨fun hne => Fin.ext ?_, fun h => h ▸ by simpa [Fin.last] using hLU.ne'⟩
  split_ifs at hne with hlt
  · exact absurd rfl hne
  · exact Nat.eq_of_le_of_lt_succ (not_lt.mp hlt) i.isLt

/-- **Relating sensitivity and accuracy** [CasacubertaShoemateVadhanWagaman2022, Lemma 6.21, p. 64]:
if `f` has sensitivity at most `Δ` and an approximate implementation `fApprox` agrees with `f` to
within `γ` everywhere, then `fApprox` has sensitivity at most `Δ + 2 γ`. -/
theorem sensitivity_of_approx {D : Type*} {Adj : D → D → Prop} {f fApprox : D → ℝ} {Δ γ : ℝ}
    (hf : Sensitivity Adj f Δ) (herr : ∀ x, |fApprox x - f x| ≤ γ) :
    Sensitivity Adj fApprox (Δ + 2 * γ) := by
  intro x y hxy
  calc |fApprox x - fApprox y|
      = |(fApprox x - f x) + (f x - f y) + (f y - fApprox y)| := by ring_nf
    _ ≤ |(fApprox x - f x) + (f x - f y)| + |f y - fApprox y| := abs_add_le _ _
    _ ≤ |fApprox x - f x| + |f x - f y| + |fApprox y - f y| := by
        rw [abs_sub_comm (f y)]
        gcongr
        exact abs_add_le _ _
    _ ≤ γ + Δ + γ := by linarith [herr x, hf hxy, herr y]
    _ = Δ + 2 * γ := by ring

/-- **OpenDP approximate-transformation combinator** (packaging
[CasacubertaShoemateVadhanWagaman2022, Lemma 6.21, p. 64]): replacing the exact real output of a
`Transformation` `T` by an approximate implementation `evalApprox` with uniform error `≤ γ` on
`D` yields a certified `Transformation` with inflated stability map `d ↦ T.stabilityMap d + 2 γ`. -/
@[expose] def approxTransformation {α Δ : Type*} [Preorder Δ] {D : Set α} {m : DataMetric α Δ}
    (T : Transformation D Set.univ m absDistMetric) (evalApprox : α → ℝ) (γ : ℝ)
    (herr : ∀ x ∈ D, |evalApprox x - T.eval x| ≤ γ) :
    Transformation D Set.univ m absDistMetric where
  eval := evalApprox
  mapsTo _ _ := Set.mem_univ _
  stabilityMap d := T.stabilityMap d + 2 * γ
  stability d x y hx hy hxy := by
    change |evalApprox x - evalApprox y| ≤ T.stabilityMap d + 2 * γ
    have hT : |T.eval x - T.eval y| ≤ T.stabilityMap d := T.stability hx hy hxy
    calc |evalApprox x - evalApprox y|
        = |(evalApprox x - T.eval x) + (T.eval x - T.eval y) + (T.eval y - evalApprox y)| := by
            ring_nf
      _ ≤ |(evalApprox x - T.eval x) + (T.eval x - T.eval y)| + |T.eval y - evalApprox y| :=
            abs_add_le _ _
      _ ≤ |evalApprox x - T.eval x| + |T.eval x - T.eval y| + |evalApprox y - T.eval y| := by
            rw [abs_sub_comm (T.eval y)]
            gcongr
            exact abs_add_le _ _
      _ ≤ γ + T.stabilityMap d + γ := by linarith [herr x hx, hT, herr y hy]
      _ = T.stabilityMap d + 2 * γ := by ring

private theorem list_abs_sum_le_sum_abs : ∀ l : List ℝ, |l.sum| ≤ (l.map abs).sum
  | [] => by simp
  | a :: t => by
    simp only [List.sum_cons, List.map_cons]
    exact (abs_add_le a t.sum).trans (add_le_add_right (list_abs_sum_le_sum_abs t) |a|)

private theorem fpIterSum_foldl_err {roundFP : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hrel : ∀ x, |roundFP x - x| ≤ u * |x|) :
    ∀ (l : List ℝ) (s₀ : ℝ),
      |l.foldl (fun acc x => roundFP (acc + x)) s₀ - (s₀ + l.sum)| ≤
        ((1 + u) ^ l.length - 1) * (|s₀| + (l.map abs).sum) := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro s₀
    simp
  | append_singleton l a ih =>
    intro s₀
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.sum_append, List.sum_singleton,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      List.length_append, List.length_singleton]
    set sStar := l.foldl (fun acc x => roundFP (acc + x)) s₀
    set s := s₀ + l.sum
    set A := |s₀| + (l.map abs).sum
    have hih : |sStar - s| ≤ ((1 + u) ^ l.length - 1) * A := ih s₀
    have hs_le : |s| ≤ A :=
      (abs_add_le s₀ l.sum).trans (add_le_add_right (list_abs_sum_le_sum_abs l) |s₀|)
    have hstep1 : |roundFP (sStar + a) - (s + a)| ≤
        |roundFP (sStar + a) - (sStar + a)| + |sStar - s| := by
      rw [show roundFP (sStar + a) - (s + a) = (roundFP (sStar + a) - (sStar + a)) + (sStar - s) by
        ring]
      exact abs_add_le _ _
    have hstep2 : |sStar + a| ≤ A + |sStar - s| + |a| := by
      have h1 : |sStar + a| ≤ |sStar - s| + |s + a| := by
        rw [show sStar + a = (sStar - s) + (s + a) by ring]
        exact abs_add_le _ _
      linarith [abs_add_le s a]
    have hpow_ge : 0 ≤ (1 + u) ^ l.length - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have hgrow : (1 + u) * (((1 + u) ^ l.length - 1) * A) ≤
        (1 + u) * (((1 + u) ^ l.length - 1) * (A + |a|)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg a)) hpow_ge) (by linarith)
    calc |roundFP (sStar + a) - (s₀ + (l.sum + a))|
        = |roundFP (sStar + a) - (s + a)| := by
          dsimp only [s]
          ring_nf
      _ ≤ u * (A + |a|) + (1 + u) * |sStar - s| := by nlinarith [hstep1, hstep2, hrel (sStar + a)]
      _ ≤ u * (A + |a|) + (1 + u) * (((1 + u) ^ l.length - 1) * (A + |a|)) := by nlinarith
      _ = ((1 + u) ^ (l.length + 1) - 1) * (|s₀| + ((l.map abs).sum + |a|)) := by
          dsimp only [A]
          rw [pow_succ]
          ring

/-- **Exact iterative floating-point summation error recurrence**
[CasacubertaShoemateVadhanWagaman2022, Theorem 6.22(1) proof recurrence, p. 65]: if `roundFP`
has relative rounding error at most `u ≥ 0` and fixes the first element of `l` (as holds for all
representable float inputs), then `|fpIterSum roundFP l - l.sum| ≤ ((1 + u)^{|l| - 1} - 1) ·
∑ |l_i|`. -/
theorem fpIterSum_sub_sum_le {roundFP : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hrel : ∀ x, |roundFP x - x| ≤ u * |x|) {l : List ℝ}
    (hhead : ∀ a t, l = a :: t → roundFP a = a) :
    |fpIterSum roundFP l - l.sum| ≤ ((1 + u) ^ (l.length - 1) - 1) * (l.map abs).sum := by
  cases l with
  | nil => simp [fpIterSum]
  | cons a t =>
    have hfix : roundFP a = a := hhead a t rfl
    simpa [fpIterSum, zero_add, hfix] using fpIterSum_foldl_err hu hrel t a

/-- **Iterative floating-point summation error on `Fin n → ℝ`** for any nearest-float rounding
operator `roundFP`: for `k`-bit binary float inputs `u : Fin n → ℝ`,
`|fpSum roundFP u - ∑ i, u i| ≤ ((1 + 2^{-(k + 1)})^{n - 1} - 1) · ∑ i, |u i|`. -/
theorem fpSum_sub_sum_le {k n : ℕ} {roundFP : ℝ → ℝ}
    (hround : ∀ x, IsNearestBinFloat k x (roundFP x))
    {u : Fin n → ℝ} (hu : ∀ i, IsBinFloat k (u i)) :
    |fpSum roundFP u - ∑ i, u i| ≤
      ((1 + (2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (n - 1) - 1) * ∑ i, |u i| := by
  have hhead : ∀ a t, List.ofFn u = a :: t → roundFP a = a := fun a t h => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (h ▸ List.mem_cons_self)
    exact isNearestBinFloat_eq_self (hu i) (hround (u i))
  simpa [fpSum, List.sum_ofFn, List.map_ofFn] using
    fpIterSum_sub_sum_le (two_zpow_pos (-(k + 1 : ℤ))).le
      (fun x => abs_sub_le_unitRoundoff_mul (hround x)) hhead

private theorem pow_one_add_sub_one_le_div {u : ℝ} {m : ℕ} (hu : 0 ≤ u) (hmu : (m : ℝ) * u < 1) :
    (1 + u) ^ m - 1 ≤ (m : ℝ) * u / (1 - (m : ℝ) * u) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hu1 : u ≤ 1 := by cast_nlinarith [hm]
    have h1mu : 0 < 1 - (m : ℝ) * u := sub_pos.mpr hmu
    have hbern : 1 - (m : ℝ) * u ≤ (1 - u) ^ m := by
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -u) m
    have hprod : (1 + u) ^ m * (1 - u) ^ m ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have hpow_le : (1 + u) ^ m ≤ 1 / (1 - (m : ℝ) * u) := by
      rw [le_div_iff₀ h1mu]
      exact (mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith) m)).trans hprod
    have hsub : 1 / (1 - (m : ℝ) * u) - 1 = (m : ℝ) * u / (1 - (m : ℝ) * u) := by
      field_simp
      ring
    linarith

private theorem pow_one_add_sub_one_le_mul {u : ℝ} {n : ℕ} (hu : 0 ≤ u)
    (hguard : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * u ≤ 1) :
    (1 + u) ^ (n - 1) - 1 ≤ (n : ℝ) * u := by
  rcases le_or_gt n 1 with hn1 | hn2
  · rw [show n - 1 = 0 by omega, pow_zero, sub_self]
    positivity
  · have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hmu_lt : ((n - 1 : ℕ) : ℝ) * u < 1 := by cast_nlinarith [hn2, hcast]
    refine (pow_one_add_sub_one_le_div hu hmu_lt).trans ?_
    rw [div_le_iff₀ (sub_pos.mpr hmu_lt)]
    nlinarith

/-- **Quadratic accuracy bound for iterative floating-point bounded sum**
[CasacubertaShoemateVadhanWagaman2022, Theorem 6.22(1), p. 64]: for `[L, U]`-bounded normal
`k`-bit float datasets of length `n` satisfying `n * (n - 1) ≤ 2 ^ (k + 1)`,
`|fpSum roundFP u - ∑ i, u i| ≤ (n^2 / 2^{k + 1}) · max |L| |U|`. -/
theorem fpBoundedSum_accuracy_le {k n : ℕ} {L U : ℝ} {roundFP : ℝ → ℝ}
    (hround : ∀ x, IsNearestBinFloat k x (roundFP x))
    (hguard : n * (n - 1) ≤ 2 ^ (k + 1))
    {u : Fin n → ℝ} (hu : ∀ i, IsBinFloat k (u i) ∧ L ≤ u i ∧ u i ≤ U) :
    |fpSum roundFP u - ∑ i, u i| ≤
      ((n : ℝ) ^ 2 / (2 : ℝ) ^ (k + 1)) * max |L| |U| := by
  have hsum_abs : ∑ i : Fin n, |u i| ≤ (n : ℝ) * max |L| |U| := by
    calc ∑ i : Fin n, |u i| ≤ ∑ _i : Fin n, max |L| |U| :=
          Finset.sum_le_sum fun i _ => abs_le.mpr
            ⟨(show -max |L| |U| ≤ L by linarith [neg_abs_le L, le_max_left |L| |U|]).trans
                (hu i).2.1,
              (hu i).2.2.trans ((le_abs_self U).trans (le_max_right |L| |U|))⟩
      _ = (n : ℝ) * max |L| |U| := by simp
  have hguardR : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(k + 1 : ℤ)) ≤ 1 := by
    have hinv : (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(k + 1 : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ two_zpow_ne_zero]
      simp
    cast_nlinarith [hguard, hinv, two_zpow_pos (-(k + 1 : ℤ))]
  have hpow := pow_one_add_sub_one_le_mul (two_zpow_pos (-(k + 1 : ℤ))).le hguardR
  have hpow_nn : 0 ≤ (1 + (2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (n - 1) - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (by linarith [two_zpow_pos (-(k + 1 : ℤ))]))
  have hmax_nn : 0 ≤ max |L| |U| := le_trans (abs_nonneg L) (le_max_left |L| |U|)
  calc |fpSum roundFP u - ∑ i, u i|
      ≤ ((1 + (2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (n - 1) - 1) * ((n : ℝ) * max |L| |U|) :=
        (fpSum_sub_sum_le hround fun i => (hu i).1).trans
          (mul_le_mul_of_nonneg_left hsum_abs hpow_nn)
    _ ≤ ((n : ℝ) * (2 : ℝ) ^ (-(k + 1 : ℤ))) * ((n : ℝ) * max |L| |U|) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = ((n : ℝ) ^ 2 / (2 : ℝ) ^ (k + 1)) * max |L| |U| := by
        rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
        field_simp

/-- **Certified OpenDP `Transformation` for iterative floating-point bounded sum**
[CasacubertaShoemateVadhanWagaman2022, Theorem 6.23(1), p. 66]: on the domain of `[L, U]`-bounded
`k`-bit binary float vectors of length `n` with `n * (n - 1) ≤ 2 ^ (k + 1)`, iterative summation
`fpSum roundFP` is certified from `hammingMetric (Fin n) ℝ` to `absDistMetric` with stability map
`d ↦ d * (U - L) + (n^2 / 2^k) * max |L| |U|`. -/
@[expose] noncomputable def fpBoundedSumTransformation (k n : ℕ) (L U : ℝ) (hLU : L ≤ U)
    (roundFP : ℝ → ℝ) (hround : ∀ x, IsNearestBinFloat k x (roundFP x))
    (hguard : n * (n - 1) ≤ 2 ^ (k + 1)) :
    Transformation {u : Fin n → ℝ | ∀ i, IsBinFloat k (u i) ∧ L ≤ u i ∧ u i ≤ U}
      Set.univ (hammingMetric (Fin n) ℝ) absDistMetric :=
  approxTransformation
    ((clampedRealSumTransformation (Fin n) L U hLU).restrictDomain fun _ hu i => (hu i).2)
    (fpSum roundFP)
    (((n : ℝ) ^ 2 / (2 : ℝ) ^ (k + 1)) * max |L| |U|)
    fun _ hu => fpBoundedSum_accuracy_le hround hguard hu

/-- **Sensitivity upper bound for iterative floating-point bounded sum**
[CasacubertaShoemateVadhanWagaman2022, Theorem 6.23(1), p. 66]: for adjacent `[L, U]`-bounded
normal `k`-bit float datasets (`hammingDist u v ≤ 1`) with `n * (n - 1) ≤ 2 ^ (k + 1)`,
`|fpSum roundFP u - fpSum roundFP v| ≤ (U - L) + (n^2 / 2^k) · max |L| |U|`. -/
theorem fpBoundedSum_sensitivity_le {k n : ℕ} {L U : ℝ} (hLU : L ≤ U) {roundFP : ℝ → ℝ}
    (hround : ∀ x, IsNearestBinFloat k x (roundFP x))
    (hguard : n * (n - 1) ≤ 2 ^ (k + 1))
    {u v : Fin n → ℝ}
    (hu : ∀ i, IsBinFloat k (u i) ∧ L ≤ u i ∧ u i ≤ U)
    (hv : ∀ i, IsBinFloat k (v i) ∧ L ≤ v i ∧ v i ≤ U)
    (huv : hammingDist u v ≤ 1) :
    |fpSum roundFP u - fpSum roundFP v| ≤
      (U - L) + ((n : ℝ) ^ 2 / (2 : ℝ) ^ k) * max |L| |U| := by
  have h := (fpBoundedSumTransformation k n L U hLU roundFP hround hguard).stability hu hv huv
  change |fpSum roundFP u - fpSum roundFP v| ≤
    (1 : ℕ) * (U - L) + 2 * (((n : ℝ) ^ 2 / (2 : ℝ) ^ (k + 1)) * max |L| |U|) at h
  refine h.trans_eq ?_
  rw [Nat.cast_one, one_mul, pow_succ]
  ring

/-- Fixed-point discretization map `u i ↦ round ((u i - M) / D)`
[CasacubertaShoemateVadhanWagaman2022, eq. (8) & Method 6.40, p. 76]. -/
@[expose] noncomputable def float2Int {ι : Type*} (M D : ℝ) (u : ι → ℝ) : ι → ℤ :=
  fun i => round ((u i - M) / D)

/-- **Float-to-integer discretization transformation**
[CasacubertaShoemateVadhanWagaman2022, Method 6.40 & Theorem 6.42, pp. 76–77]: maps
`[L, U]`-bounded real tables into `[⌊(L - M) / D⌋, ⌈(U - M) / D⌉]`-bounded integer tables with
`1`-stability under `hammingMetric`. -/
@[expose] noncomputable def float2IntTransformation (ι : Type*) [Fintype ι]
    (L U M D : ℝ) (hD : 0 < D) :
    Transformation {u : ι → ℝ | ∀ i, L ≤ u i ∧ u i ≤ U}
      {z : ι → ℤ | ∀ i, ⌊(L - M) / D⌋ ≤ z i ∧ z i ≤ ⌈(U - M) / D⌉}
      (hammingMetric ι ℝ) (hammingMetric ι ℤ) where
  eval := float2Int M D
  mapsTo u hu i := by
    dsimp only [float2Int]
    refine ⟨?_, ?_⟩
    · have h1 : (L - M) / D ≤ (u i - M) / D :=
        div_le_div_of_nonneg_right (by linarith [(hu i).1]) hD.le
      rw [round_eq]
      exact Int.floor_mono (by linarith)
    · have h1 : (u i - M) / D ≤ (U - M) / D :=
        div_le_div_of_nonneg_right (by linarith [(hu i).2]) hD.le
      have h3 : (round ((u i - M) / D) : ℝ) < (⌈(U - M) / D⌉ : ℝ) + 1 := by
        linarith [round_le_add_half ((u i - M) / D), Int.le_ceil ((U - M) / D)]
      have h4 : round ((u i - M) / D) < ⌈(U - M) / D⌉ + 1 := by exact_mod_cast h3
      omega
  stabilityMap d := d
  stability _ _ _ _ _ hxy :=
    (hammingDist_comp_le_hammingDist fun _ x => round ((x - M) / D)).trans hxy

/-- **End-to-end float-to-integer Discrete Laplace bounded sum measurement**
[CasacubertaShoemateVadhanWagaman2022, Method 6.40 & Corollaries 6.43–6.44, pp. 76–77]: chains
`float2IntTransformation`, `clampedIntSumTransformation`, `discreteLaplaceMeasurement`, and
deterministic rescaling `z ↦ z · D + M · |ι|`, achieving exact pure DP with
`privacyMap d = d * (⌈(U - M) / D⌉ - ⌊(L - M) / D⌋).toNat / t`. Generalizes Method 6.40's
default shift (`max {L, 0}` or `min {U, 0}`) to arbitrary `M : ℝ`, and enforces `[L, U]` via
`inputDomain` (matching §1.5) rather than re-clamping `.eval`. -/
@[expose] noncomputable def float2IntLaplaceMeasurement (ι : Type*) [Fintype ι]
    (L U M D : ℝ) (hD : 0 < D) (t : ℝ) (ht : 0 < t) :
    Measurement (β := ℝ) {u : ι → ℝ | ∀ i, L ≤ u i ∧ u i ≤ U}
      (hammingMetric ι ℝ) pureDPMeasure.toPrivacyMeasure :=
  ((discreteLaplaceMeasurement t ht).compTransformation
    ((clampedIntSumTransformation ι ⌊(L - M) / D⌋ ⌈(U - M) / D⌉).comp
      (float2IntTransformation ι L U M D hD))).postProcess
    fun z => (z : ℝ) * D + M * Fintype.card ι

/-- **Sensitivity of discretized integer bounded sum**
[CasacubertaShoemateVadhanWagaman2022, Theorem 6.42, p. 77]: on `[L, U]`-bounded real datasets
`u, v : ι → ℝ` at Hamming distance `≤ d`, the integer-discretized sums `∑ i, float2Int M D · i`
differ by at most `d · (⌈(U - M) / D⌉ - ⌊(L - M) / D⌋).toNat`. -/
theorem float2Int_sum_sensitivity_le {ι : Type*} [Fintype ι]
    {L U M D : ℝ} (hD : 0 < D) {d : ℕ} {u v : ι → ℝ}
    (hu : ∀ i, L ≤ u i ∧ u i ≤ U) (hv : ∀ i, L ≤ v i ∧ v i ≤ U) (huv : hammingDist u v ≤ d) :
    Int.natAbs (∑ i, float2Int M D u i - ∑ i, float2Int M D v i) ≤
      d * (⌈(U - M) / D⌉ - ⌊(L - M) / D⌋).toNat :=
  ((clampedIntSumTransformation ι ⌊(L - M) / D⌋ ⌈(U - M) / D⌉).comp
    (float2IntTransformation ι L U M D hD)).stability hu hv huv

/-- **Pure differential privacy of `float2IntLaplaceMeasurement`**
[CasacubertaShoemateVadhanWagaman2022, Corollaries 6.43–6.44, p. 77]: on `[L, U]`-bounded real
datasets under Hamming-1 adjacency, `float2IntLaplaceMeasurement` is pure
`((⌈(U - M) / D⌉ - ⌊(L - M) / D⌋).toNat / t, 0)`-differentially private. -/
theorem differentiallyPrivate_float2IntLaplaceMeasurement (ι : Type*) [Fintype ι]
    (L U M : ℝ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    DifferentiallyPrivate
      (fun u v : ι → ℝ =>
        (∀ i, L ≤ u i ∧ u i ≤ U) ∧ (∀ i, L ≤ v i ∧ v i ≤ U) ∧ hammingDist u v ≤ 1)
      (float2IntLaplaceMeasurement ι L U M D hD t ht).eval
      (((⌈(U - M) / D⌉ - ⌊(L - M) / D⌋).toNat : ℝ) / t) 0 := by
  intro u v ⟨hu, hv, huv⟩ S
  have h := (float2IntLaplaceMeasurement ι L U M D hD t ht).privacy (d := 1) hu hv huv S
  simpa [float2IntLaplaceMeasurement, Measurement.postProcess, Measurement.compTransformation,
    Transformation.comp, discreteLaplaceMeasurement, clampedIntSumTransformation,
    float2IntTransformation] using h

/-- **Deterministic discretization accuracy of `float2Int`**
[CasacubertaShoemateVadhanWagaman2022, Theorem 6.47, p. 77]: for discretization step `D > 0`,
rounding each coordinate to the nearest integer introduces total rescaled error at most
`|ι| · D / 2` (equivalently `|ι| / 2` in integer units). -/
theorem float2Int_sum_error_le {ι : Type*} [Fintype ι] (M : ℝ) {D : ℝ} (hD : 0 < D) (u : ι → ℝ) :
    |((∑ i, float2Int M D u i : ℤ) : ℝ) * D + M * Fintype.card ι - ∑ i, u i| ≤
      (Fintype.card ι : ℝ) * D / 2 := by
  have hsum : (∑ i, u i - M * Fintype.card ι) / D = ∑ i : ι, (u i - M) / D := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_comm]
  have hunit : |((∑ i, float2Int M D u i : ℤ) : ℝ) - (∑ i, u i - M * Fintype.card ι) / D| ≤
      (Fintype.card ι : ℝ) / 2 := by
    rw [hsum, Int.cast_sum, ← Finset.sum_sub_distrib]
    calc |∑ i : ι, ((float2Int M D u i : ℝ) - (u i - M) / D)|
        ≤ ∑ i : ι, |(float2Int M D u i : ℝ) - (u i - M) / D| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [abs_sub_comm]
          exact abs_sub_round ((u i - M) / D)
      _ = (Fintype.card ι : ℝ) / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hrew : ((∑ i, float2Int M D u i : ℤ) : ℝ) * D + M * Fintype.card ι - ∑ i, u i =
      (((∑ i, float2Int M D u i : ℤ) : ℝ) - (∑ i, u i - M * Fintype.card ι) / D) * D := by
    field_simp
    ring
  rw [hrew, abs_mul, abs_of_pos hD]
  nlinarith

/-- **End-to-end accuracy tail bound for `float2IntLaplaceMeasurement`**: combining Theorem 6.47's
discretization error `|ι| D / 2` with the discrete Laplace tail gives
`Pr[|Y - ∑ u_i| > r + |ι| D / 2] ≤ 2 exp (-r / (t D))` for every `r : ℝ`. -/
theorem float2IntLaplaceMeasurement_accuracy {ι : Type*} [Fintype ι]
    (L U M : ℝ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (u : ι → ℝ) (r : ℝ) :
    ((float2IntLaplaceMeasurement ι L U M D hD t ht).eval u).toOuterMeasure
        {y : ℝ | r + (Fintype.card ι : ℝ) * D / 2 < |y - ∑ i, u i|} ≤
      ENNReal.ofReal (2 * Real.exp (-r / (t * D))) := by
  rcases le_total 0 r with hr | hr
  · have heval : (float2IntLaplaceMeasurement ι L U M D hD t ht).eval u =
        (discreteLaplace t ht).map
          (fun z : ℤ => ((∑ i, float2Int M D u i + z : ℤ) : ℝ) * D + M * Fintype.card ι) := by
      simp only [float2IntLaplaceMeasurement, Measurement.postProcess,
        Measurement.compTransformation, Transformation.comp, discreteLaplaceMeasurement,
        clampedIntSumTransformation, float2IntTransformation, Function.comp_apply,
        addNoise_eq_map, PMF.map_comp]
      rfl
    rw [heval, PMF.toOuterMeasure_map_apply]
    have hsub :
        ((fun z : ℤ => ((∑ i, float2Int M D u i + z : ℤ) : ℝ) * D + M * Fintype.card ι) ⁻¹'
          {y : ℝ | r + (Fintype.card ι : ℝ) * D / 2 < |y - ∑ i, u i|}) ⊆
        {z : ℤ | r / D < |(z : ℝ)|} := fun z hz => by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
      have hdiscD := float2Int_sum_error_le M hD u
      have htri : |((∑ i, float2Int M D u i + z : ℤ) : ℝ) * D + M * Fintype.card ι - ∑ i, u i| ≤
          |((∑ i, float2Int M D u i : ℤ) : ℝ) * D + M * Fintype.card ι - ∑ i, u i| +
            |(z : ℝ)| * D := by
        have hrew : ((∑ i, float2Int M D u i + z : ℤ) : ℝ) * D + M * Fintype.card ι - ∑ i, u i =
            (((∑ i, float2Int M D u i : ℤ) : ℝ) * D + M * Fintype.card ι - ∑ i, u i) +
              (z : ℝ) * D := by
          push_cast
          ring
        rw [hrew]
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hD])
      rw [div_lt_iff₀ hD]
      linarith
    refine (OuterMeasure.mono _ hsub).trans ?_
    rw [show -r / (t * D) = -(r / D) / t by field_simp]
    exact discreteLaplace_toOuterMeasure_lt_abs_le t ht (div_nonneg hr hD.le)
  · refine (Probability.PMF.toOuterMeasure_le_one _ _).trans (ENNReal.one_le_ofReal.mpr ?_)
    linarith [Real.one_le_exp (div_nonneg (neg_nonneg.mpr hr) (mul_pos ht hD).le)]

end FloatSummation

section Witnesses

/-- Concrete non-vacuous witness of the Haney et al. (2022) precision-based attack on 64-bit
IEEE-754 doubles (`k = 52`): there exists a nearest-float rounding operator `roundFP` for which
adding noise supported on `2^{-54}` to a `0`/`1` counting query breaks both pure `(ε, 0)`-DP and
approximate `(ε, 1 / 2)`-DP for every `ε : ℝ`. -/
private example :
    ∃ roundFP : ℝ → ℝ, (∀ z, IsNearestBinFloat 52 z (roundFP z)) ∧ ∀ ε : ℝ,
      ¬ DifferentiallyPrivate (fun b₁ b₂ : Bool => b₁ ≠ b₂)
        (fun b => (PMF.pure ((2 : ℝ) ^ (-54 : ℤ))).map
          (fun r => roundFP ((if b then (1 : ℝ) else 0) + r))) ε 0 ∧
      ¬ DifferentiallyPrivate (fun b₁ b₂ : Bool => b₁ ≠ b₂)
        (fun b => (PMF.pure ((2 : ℝ) ^ (-54 : ℤ))).map
          (fun r => roundFP ((if b then (1 : ℝ) else 0) + r))) ε (ENNReal.ofReal (1 / 2)) := by
  obtain ⟨bround, hb⟩ := exists_bankersRound (k := 52) (by omega)
  have hround : ∀ z, IsNearestBinFloat 52 z (bround z) := fun z => (hb z).1
  refine ⟨bround, hround, fun ε => ?_⟩
  have hnot : ¬ IsIntMultiple ((2 : ℝ) ^ (-((52 : ℕ) + 1 : ℤ))) ((2 : ℝ) ^ (-54 : ℤ)) := by
    rintro ⟨z, hz⟩
    rw [show (2 : ℝ) ^ (-((52 : ℕ) + 1 : ℤ)) = 2 * (2 : ℝ) ^ (-54 : ℤ) by norm_num] at hz
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-54 : ℤ) := by positivity
    have hmul : (1 : ℝ) = (z : ℝ) * 2 := mul_right_cancel₀ hpos.ne' (by linarith)
    have hzZ : (1 : ℤ) = z * 2 := by exact_mod_cast hmul
    omega
  have hsupp : ∀ r ∈ (PMF.pure ((2 : ℝ) ^ (-54 : ℤ))).support, IsBinFloat 52 r := fun r hr => by
    have hr' : r = (2 : ℝ) ^ (-54 : ℤ) := by simpa using hr
    rw [hr']
    exact isBinFloat_zpow 52 (-54)
  refine ⟨not_differentiallyPrivate_zero_fpAddNoise hround
      (x := false) (y := true) Bool.false_ne_true rfl rfl hsupp
      (r₀ := (2 : ℝ) ^ (-54 : ℤ)) (by simp) hnot ε,
    not_differentiallyPrivate_fpAddNoise_of_not_intMultiple hround
      (x := false) (y := true) Bool.false_ne_true rfl rfl hsupp ε ?_⟩
  have hmass : (PMF.pure ((2 : ℝ) ^ (-54 : ℤ))).toOuterMeasure
      {r : ℝ | ¬ IsIntMultiple ((2 : ℝ) ^ (-((52 : ℕ) + 1 : ℤ))) r} = 1 := by
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hnot, not_false_eq_true,
      ↓reduceIte]
  rw [hmass]
  exact ENNReal.ofReal_lt_one.mpr (by norm_num)

/-- Concrete non-vacuous witness of Casacuberta et al. (CCS 2022) Example Attack 5.13 (`k = 52`,
`j = 4`, `m = -1`, `n = 17`): iterative and idealized compensated 64-bit floating-point bounded sum
both exhibit a `16×` sensitivity blow-up (`2^{-49} = 16 · 2^{-53}`). -/
private example :
    ∃ (bround : ℝ → ℝ) (u v : Fin 17 → ℝ),
      (∀ x, IsBankersRound 52 x (bround x)) ∧
      hammingDist u v = 1 ∧
      |fpSum bround u - fpSum bround v| = (2 : ℝ) ^ (-49 : ℤ) ∧
      |fpSum bround u - fpSum bround v| = 16 * (2 : ℝ) ^ (-53 : ℤ) := by
  obtain ⟨bround, hb⟩ := exists_bankersRound (k := 52) (by omega)
  obtain ⟨u, v, _, _, hdist, hval, hblow, _⟩ :=
    exists_fpSum_sensitivity_blowup (k := 52) (j := 4) (m := -1) hb (by omega) (by omega)
  refine ⟨bround, u, v, hb, hdist, by simpa using hval, ?_⟩
  rw [hblow]
  norm_num

/-- Concrete non-vacuous witness of Casacuberta et al. (CCS 2022) Method 6.40 float-to-integer
bounded sum (`n = 10`, `[0, 1]`, `M = 0`, `D = 1/100`, `t = 100`), delivering exact pure `1`-DP
and non-trivial finite-sample accuracy tail `≤ 2 exp (-3) < 1`. -/
private example (u : Fin 10 → ℝ) :
    (float2IntLaplaceMeasurement (Fin 10) 0 1 0 (1 / 100) (by norm_num) 100
      (by norm_num)).privacyMap 1 = 1 ∧
    ((float2IntLaplaceMeasurement (Fin 10) 0 1 0 (1 / 100) (by norm_num) 100 (by norm_num)).eval
      u).toOuterMeasure {y : ℝ | 3 + 10 * (1 / 100) / 2 < |y - ∑ i, u i|} ≤
      ENNReal.ofReal (2 * Real.exp (-3)) ∧
    ENNReal.ofReal (2 * Real.exp (-3)) < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change ((1 * (⌈(1 - 0 : ℝ) / (1 / 100)⌉ -
      ⌊(0 - 0 : ℝ) / (1 / 100)⌋).toNat : ℕ) : ℝ) / 100 = 1
    norm_num
  · simpa using float2IntLaplaceMeasurement_accuracy (ι := Fin 10) 0 1 0 (D := 1 / 100) (t := 100)
      (by norm_num) (by norm_num) u 3
  · refine ENNReal.ofReal_lt_one.mpr ?_
    have h1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    have h3 : (2 : ℝ) < Real.exp 3 := h1.trans (Real.exp_lt_exp.mpr (by norm_num))
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp 3 := Real.exp_pos 3
    rw [← div_eq_mul_inv, div_lt_one hexp_pos]
    exact h3

end Witnesses

end Cslib.Privacy
