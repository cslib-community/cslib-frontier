/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainParallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log

set_option linter.privateModule false

/-!
# Checked tests for Corollary 5.4: Figure 7 on Figure 2 with a vanishing error

Exercises `CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainParallel` as a client.

1. **A satisfying instance.** `ℓout = λ` output bits, `n = 2 ^ (3 ⌊log₂ λ⌋)` bins (between `λ³/8`
   and `λ³` for `λ ≥ 1`) and `m = 2 ^ (6 (⌊log₂ λ⌋ + 1))` balls (between `λ⁶` and `64 λ⁶`). All
   three are computable in polynomial time from unary, `m` is polynomially bounded, and
   `max (ℓout², 1) · n · λ ≤ m` at every `λ`, so every hypothesis of Corollary 5.4 on the
   parameters holds. It applies to every one-way function and to every secure length-doubling
   generator, and its bound on the error gives an error that tends to zero. With `n − 1` points, a
   programmed key, of at most about `16 λ³` encoded bits, is shorter from `λ = 128` on than the
   truth table of `ℓout` bits per point (`λ (n − 1)` bits, between about `λ⁴/8` and `λ⁴`; module
   docstring of `CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic`).
2. **Theorem 5.1's hypothesis.** The instance also has `m = ω(n log λ)`, so the chosen-member form
   (`GeneralFunctionalProgPrivate`) applies to it as well.
3. **Error values.** At `λ = 4` there are `64` bins and `2 ^ 18` balls, and the error
   `4 · √(64/2^18)/2` is `1/32`, below the bound `1/(2√4) = 1/4`.
-/

namespace CslibFrontierTests.Crypto.ProgrammablePRFSmallDomainParallel

open Cslib Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. An instance with `ℓout = λ`, `Θ(λ³)` bins and `Θ(λ⁶)` balls -/

/-- The logarithm of the number of bins: `3 ⌊log₂ λ⌋`. -/
private def binBits (n : ℕ) : ℕ := 3 * Nat.log 2 n

/-- The logarithm of the number of balls: `6 (⌊log₂ λ⌋ + 1)`. -/
private def ballBits (n : ℕ) : ℕ := 6 * (Nat.log 2 n + 1)

private theorem computableInPolyTime_binBits : ComputableInPolyTime binBits encUnary encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) ComputableInPolyTime.unary_log_two

private theorem computableInPolyTime_ballBits :
    ComputableInPolyTime ballBits encUnary encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6)
    (ComputableInPolyTime.unary_add' ComputableInPolyTime.unary_log_two
      (ComputableInPolyTime.const 1))

private theorem polynomiallyBounded_balls : PolynomiallyBounded fun n => 2 ^ ballBits n :=
  polynomiallyBounded_two_pow_mul_log 6

/-- `n ≤ P³` for `P = 2 ^ (⌊log₂ λ⌋ + 1)`. -/
private theorem two_pow_binBits_le (n : ℕ) : 2 ^ binBits n ≤ (2 ^ (Nat.log 2 n + 1)) ^ 3 := by
  rw [← pow_mul]
  exact Nat.pow_le_pow_right two_pos (by simp only [binBits]; omega)

/-- `max (ℓout², 1) · n · λ ≤ m` at every `λ`: with `P = 2 ^ (⌊log₂ λ⌋ + 1) > λ`, the left side is
at most `P² · P³ · P = m`. -/
private theorem many (n : ℕ) : max (n ^ 2) 1 * 2 ^ binBits n * n ≤ 2 ^ ballBits n := by
  have hP : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hmax : max (n ^ 2) 1 ≤ (2 ^ (Nat.log 2 n + 1)) ^ 2 :=
    max_le (Nat.pow_le_pow_left hP.le 2) (Nat.one_le_pow _ _ (Nat.two_pow_pos _))
  calc max (n ^ 2) 1 * 2 ^ binBits n * n
      ≤ (2 ^ (Nat.log 2 n + 1)) ^ 2 * (2 ^ (Nat.log 2 n + 1)) ^ 3 * 2 ^ (Nat.log 2 n + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul hmax (two_pow_binBits_le n)) hP.le
    _ = 2 ^ ballBits n := by
        simp only [ballBits]
        ring

/-- Corollary 5.4 from a one-way function applies to the instance: some generator makes the scheme
programming correct, with an error of at most `1/(2√λ)` for all large `λ`. -/
example {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ generator : List Bool → List Bool,
      ((GGM.smallDomainPRF generator binBits ballBits).parallel fun n => n).ProgrammingCorrect ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          (n : ℝ≥0) * GGM.binBallError binBits ballBits n ≤ (2 * NNReal.sqrt n)⁻¹ := by
  obtain ⟨generator, h⟩ := hf.exists_smallDomainParallel
  obtain ⟨-, -, -, hcorrect, -, -, hbound⟩ := h computableInPolyTime_binBits
    computableInPolyTime_ballBits ComputableInPolyTime.id' polynomiallyBounded_balls
    (Filter.Eventually.of_forall many)
  exact ⟨generator, hcorrect, hbound⟩

/-- From a secure length-doubling generator, Corollary 5.4 bounds the instance's error
`λ · √(n/m)/2` by `1/(2√λ)`, so it tends to zero. -/
example {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ≥0) * GGM.binBallError binBits ballBits n)
      Filter.atTop (nhds 0) := by
  obtain ⟨-, -, -, -, -, -, hbound⟩ := hgenerator.smallDomainParallel_secure hdouble
    computableInPolyTime_binBits computableInPolyTime_ballBits ComputableInPolyTime.id'
    polynomiallyBounded_balls (Filter.Eventually.of_forall many)
  have hlim : Filter.Tendsto (fun n : ℕ => (2 * NNReal.sqrt n)⁻¹) Filter.atTop (nhds 0) := by
    rw [← NNReal.tendsto_coe]
    simp only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_sqrt, NNReal.coe_natCast,
      NNReal.coe_zero]
    exact tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop two_pos
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ => zero_le) hbound

/-! ### 2. The chosen-member form under Theorem 5.1's hypothesis -/

/-- `m = ω(n log λ)` for the instance: from `λ ≥ 2 ^ c` on, `c ≤ log₂ λ`, so
`c · n · log₂ λ ≤ P · P³ · P ≤ m` for `P = 2 ^ (⌊log₂ λ⌋ + 1)`. -/
private theorem manyLog (c : ℕ) :
    ∀ᶠ n in Filter.atTop, c * 2 ^ binBits n * Nat.log 2 n ≤ 2 ^ ballBits n := by
  filter_upwards [Filter.eventually_ge_atTop (2 ^ c)] with n hn
  have hc : c ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn
  have hL : Nat.log 2 n < 2 ^ (Nat.log 2 n + 1) :=
    Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  calc c * 2 ^ binBits n * Nat.log 2 n
      ≤ 2 ^ (Nat.log 2 n + 1) * (2 ^ (Nat.log 2 n + 1)) ^ 3 * 2 ^ (Nat.log 2 n + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (hc.trans hL.le) (two_pow_binBits_le n)) hL.le
    _ ≤ 2 ^ ballBits n := by
        simp only [ballBits]
        rw [← pow_mul, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right two_pos (by omega)

/-- `(ℓout · √(n/m)/2)`-general functional programming privacy in the library's chosen-member sense
applies to the instance. -/
example {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n) :
    ((GGM.smallDomainPRF generator binBits ballBits).parallel fun n => n)
      |>.GeneralFunctionalProgPrivate (ProgrammablePRF.encParallelProgKey GGM.encSmallDomainProgKey)
      (fun n => n * GGM.binBallError binBits ballBits n) :=
  hgenerator.smallDomainParallel_generalFunctionalProgPrivate hdouble
    computableInPolyTime_binBits computableInPolyTime_ballBits ComputableInPolyTime.id'
    polynomiallyBounded_balls manyLog

/-! ### 3. Error values -/

/-- At `λ = 4`: `64` bins and `2 ^ 18` balls give the error `4 · √(64/2^18)/2 = 1/32`. -/
example : (4 : ℝ≥0) * GGM.binBallError binBits ballBits 4 = 1 / 32 := by
  have hlog : Nat.log 2 4 = 2 := by decide
  have hsqrt : NNReal.sqrt (1 / 4096) = 1 / 64 := by
    rw [NNReal.sqrt_eq_iff_eq_sq]
    norm_num
  simp only [GGM.binBallError, binBits, ballBits, hlog]
  norm_num [hsqrt]

/-- At `λ = 4` the bound `1/(2√λ)` is `1/4`. -/
example : (2 * NNReal.sqrt 4)⁻¹ = 1 / 4 := by
  have hsqrt : NNReal.sqrt 4 = 2 := by
    rw [NNReal.sqrt_eq_iff_eq_sq]
    norm_num
  rw [hsqrt]
  norm_num

end CslibFrontierTests.Crypto.ProgrammablePRFSmallDomainParallel
