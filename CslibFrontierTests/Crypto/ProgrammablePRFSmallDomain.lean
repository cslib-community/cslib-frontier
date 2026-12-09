/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainCorrect
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainEfficiency
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainPseudorandom
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainRandomSim
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log

set_option linter.privateModule false

/-!
# Checked tests for Figure 2 on GGM: Theorem 5.1, Corollary 5.2, key sizes and small instances

Exercises `CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomain` and the results built on
it as a client.

1. **A satisfying instance of the parameter hypotheses.** The schedule has `2 ^ (⌊log₂ λ⌋ + 1)`
   bins, between `λ` and `2 λ`, and `2 ^ (3 (⌊log₂ λ⌋ + 1))` balls, between `λ³` and `8 λ³`.
   Both counts are polynomially bounded, so that `binBits λ ≤ λ` for all large `λ`, with
   logarithms computable in polynomial time, and the number of balls is `ω(n · log λ)` for `n`
   bins. These give all the hypotheses on `binBits` and `ballBits` of Lemma B.1, Theorem 5.1
   (efficiency, correctness, pseudorandomness and privacy) and Corollary 5.2, which therefore
   apply to every secure length-doubling generator; the generator stays a hypothesis. The error
   `√(n/m)/2` of the schedule is `1/16` at `λ = 4`, and with `4` bins and one ball it is `1`, where
   privacy says nothing.
2. **Small instances.** `padTo`, `leafBin`, `shiftBin`, `xorTarget`, `smallDomainEval` and
   `smallDomainPEval` on concrete words. The toy generator `s ↦ s ++ s` is not pseudorandom: every
   GGM leaf equals the key, so all balls land in one bin.
3. **Key sizes.** The schedule's balls are longer than `λ` up to `λ = 11`, where
   `max λ (ballBits λ)` in `GGM.smallDomainPRF_keySizeBounded` is `ballBits λ`. The encoded lengths
   of concrete keys of the toy instances attain the bounds; with `λ = 1` and `2 ^ 3` balls a
   programmed key holds three co-path seeds, more than a bound with `λ` in place of
   `max λ (ballBits λ)` allows.
-/

namespace CslibFrontierTests.Crypto.ProgrammablePRFSmallDomain

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-! ### 1. A schedule satisfying the parameter hypotheses -/

/-- The logarithm of the number of bins: `⌊log₂ λ⌋ + 1`. -/
private def binBits (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- The logarithm of the number of balls: `3 (⌊log₂ λ⌋ + 1)`. -/
private def ballBits (n : ℕ) : ℕ := 3 * (Nat.log 2 n + 1)

private theorem computableInPolyTime_binBits : ComputableInPolyTime binBits encUnary encUnary :=
  ComputableInPolyTime.unary_add' ComputableInPolyTime.unary_log_two (ComputableInPolyTime.const 1)

private theorem computableInPolyTime_ballBits :
    ComputableInPolyTime ballBits encUnary encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) computableInPolyTime_binBits

private theorem polynomiallyBounded_bins : PolynomiallyBounded fun n => 2 ^ binBits n := by
  simpa only [binBits, one_mul] using polynomiallyBounded_two_pow_mul_log 1

private theorem polynomiallyBounded_balls : PolynomiallyBounded fun n => 2 ^ ballBits n :=
  polynomiallyBounded_two_pow_mul_log 3

/-- `m = ω(n · log λ)`: from `λ ≥ 2 ^ c` on, `c ≤ log₂ λ < n`, so `c · n · log₂ λ ≤ n³ = m`. -/
private theorem many (c : ℕ) :
    ∀ᶠ n in Filter.atTop, c * 2 ^ binBits n * Nat.log 2 n ≤ 2 ^ ballBits n := by
  filter_upwards [Filter.eventually_ge_atTop (2 ^ c)] with n hn
  have hc : c ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn
  have hL : Nat.log 2 n < 2 ^ binBits n :=
    Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  calc c * 2 ^ binBits n * Nat.log 2 n ≤ 2 ^ binBits n * 2 ^ binBits n * 2 ^ binBits n :=
        Nat.mul_le_mul (Nat.mul_le_mul (hc.trans hL.le) le_rfl) hL.le
    _ = 2 ^ ballBits n := by
        simp only [binBits, ballBits]
        ring

/-- Programming correctness (toward Theorem 5.1) applies with about `λ` bins and `λ³` balls to
every secure length-doubling generator. -/
example {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n) :
    (GGM.smallDomainPRF generator binBits ballBits).ProgrammingCorrect :=
  hgenerator.smallDomainPRF_programmingCorrect hdouble computableInPolyTime_binBits
    computableInPolyTime_ballBits polynomiallyBounded_balls many

/-- Figure 2 on GGM is strict PPT for the schedule. -/
example {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) :
    (GGM.smallDomainPRF generator binBits ballBits).IsPPT GGM.encSmallDomainKey
      GGM.encSmallDomainProgKey :=
  GGM.smallDomainPRF_isPPT hgenerator.polyTime computableInPolyTime_binBits
    computableInPolyTime_ballBits polynomiallyBounded_balls

/-- Pseudorandomness (toward Theorem 5.1) applies to the schedule: `binBits λ ≤ λ` for all large
`λ` because the number of bins is polynomially bounded. -/
example {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n) :
    (GGM.smallDomainPRF generator binBits ballBits).Pseudorandom :=
  hgenerator.smallDomainPRF_pseudorandom hdouble computableInPolyTime_binBits
    computableInPolyTime_ballBits
    ((PolynomiallyBounded.eventually_lt_two_pow polynomiallyBounded_bins).mono fun _ hn =>
      ((Nat.pow_lt_pow_iff_right one_lt_two).1 hn).le)
    polynomiallyBounded_balls

/-- The key sizes for the schedule, for every generator. -/
example (generator : List Bool → List Bool) :
    (GGM.smallDomainPRF generator binBits ballBits).KeySizeBounded GGM.encSmallDomainKey
      GGM.encSmallDomainProgKey (fun n => 4 * n + 2 + binBits n)
      (fun n => (4 * n + 6) * max n (ballBits n) + 2 * n + 4 + binBits n) :=
  GGM.smallDomainPRF_keySizeBounded generator binBits ballBits

/-- Theorem 5.1, privacy, applies to the schedule. -/
example {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n) :
    (GGM.smallDomainPRF generator binBits ballBits).XorFunctionalProgPrivate
      GGM.encSmallDomainProgKey (GGM.binBallError binBits ballBits) :=
  hgenerator.smallDomainPRF_xorFunctionalProgPrivate hdouble computableInPolyTime_binBits
    computableInPolyTime_ballBits polynomiallyBounded_balls

/-- Theorem 5.1, all parts with the key sizes, applies to the schedule. -/
example {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n) :=
  hgenerator.smallDomainPRF_secure hdouble computableInPolyTime_binBits
    computableInPolyTime_ballBits polynomiallyBounded_balls many

/-- Corollary 5.2, with its strict-PPT simulator of uniform strings, applies to the schedule. -/
example {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n) :=
  hgenerator.smallDomainPRF_xorProgPrivate_randomSim hdouble computableInPolyTime_binBits
    computableInPolyTime_ballBits polynomiallyBounded_balls

/-- The error of the schedule at `λ = 4`: `8` bins and `512` balls give `√(8/512)/2 = 1/16`. -/
example : GGM.binBallError binBits ballBits 4 = 1 / 16 := by
  have hlog : Nat.log 2 4 = 2 := by decide
  have hsqrt : NNReal.sqrt (1 / 64) = 1 / 8 := by
    rw [NNReal.sqrt_eq_iff_eq_sq]
    norm_num
  simp only [GGM.binBallError, binBits, ballBits, hlog]
  norm_num [hsqrt]

/-- With `4` bins and one ball (`m = n / 4`) the error `√(n/m)/2` is `1` at every `λ`, so privacy
says nothing; it is below one exactly when `m > n / 4`. -/
example (n : ℕ) : GGM.binBallError (fun _ => 2) (fun _ => 0) n = 1 := by
  have hsqrt : NNReal.sqrt 4 = 2 := by
    rw [NNReal.sqrt_eq_iff_eq_sq]
    norm_num
  simp only [GGM.binBallError]
  norm_num [hsqrt]

/-! ### 2. Small instances -/

example : GGM.padTo 4 [true] = [true, false, false, false] := by decide

example : GGM.padTo 1 [true, false] = [true, false] := by decide

example : GGM.leafBin 2 [true, false, true] = 2 := by decide

example : GGM.shiftBin 2 3 [false, true] = 0 := by decide

/-- A valid point is kept when the XOR member's first bit is `true`, and replaced by the special
bin otherwise; an invalid point gives a word of the wrong length. -/
example : GGM.xorTarget (fun _ => 2) 0 [true, false] [true] = [true, false] := by decide

example : GGM.xorTarget (fun _ => 2) 0 [true, false] [false, true] = [true, true] := by decide

example : GGM.xorTarget (fun _ => 2) 0 [true, true] [true] = [false, false, false] := by decide

/-- The toy generator `s ↦ s ++ s`: both children of a GGM node equal the node. -/
private def doubler (s : List Bool) : List Bool := s ++ s

/-- One ball (`ballBits = 0`), two bins (`binBits = 1`): the ball's leaf is the key `[true, false]`,
in bin `1`, so bin `1` has odd load and bin `0` even load. The padding key starts with `false`. -/
example : GGM.smallDomainEval doubler (fun _ => 1) (fun _ => 0) 2
    ⟨[true, false], [false, true], [false]⟩ [true] = [true] := by decide

example : GGM.smallDomainEval doubler (fun _ => 1) (fun _ => 0) 2
    ⟨[true, false], [false, true], [false]⟩ [false] = [false] := by decide

/-- With offset `1`, the ball moves to bin `0`. -/
example : GGM.smallDomainEval doubler (fun _ => 1) (fun _ => 0) 2
    ⟨[true, false], [false, true], [true]⟩ [false] = [true] := by decide

/-- Programming the toy instance (offset `0`) at its one valid point `[false]` to its current value
`[false]` targets the special bin `1` and punctures the key at its only ball. The programmed key
keeps the value `[false]` at `[false]`, and at the special point `[true]` the load of bin `1`
drops to zero, so the value there changes from `[true]` to `[false]`. -/
example : GGM.smallDomainPEval doubler (fun _ => 1) (fun _ => 0) 2
      ⟨GGM.ggmPunctureWord doubler [true, false] (GGM.padTo 2 []), [false, true], [false]⟩
      [false] = [false] ∧
    GGM.smallDomainPEval doubler (fun _ => 1) (fun _ => 0) 2
      ⟨GGM.ggmPunctureWord doubler [true, false] (GGM.padTo 2 []), [false, true], [false]⟩
      [true] = [false] := by decide

/-! ### 3. Key sizes -/

/-- The schedule's balls have `12` bits at `λ = 11`, more than `λ`, so a programmed key holds
`12` co-path seeds there; at `λ = 12` they have `λ` bits. -/
example : 11 < ballBits 11 ∧ ballBits 12 ≤ 12 := by decide

/-- The master key of the toy instance (`λ = 2`, one offset bit) has `4 λ + 2 + 1 = 11` encoded
bits, the bound. -/
example : (GGM.encSmallDomainKey ⟨[true, false], [false, true], [false]⟩).length = 11 := by
  simp [GGM.encSmallDomainKey_apply]

/-- A programmed key of the toy instance (`λ = 2`, one ball): the key `[true, false]` punctured at
the padded ball `[false, false]`. Its `37` encoded bits attain the bound
`(4 λ + 6) · max λ 0 + 2 λ + 4 + 1`. -/
example : (GGM.encSmallDomainProgKey
    ⟨GGM.ggmPunctureWord doubler [true, false] (GGM.padTo 2 []), [false, true], [false]⟩).length =
    (4 * 2 + 6) * max 2 0 + 2 * 2 + 4 + 1 := by
  simp [GGM.encSmallDomainProgKey_apply, GGM.encPuncturedKeyWord_apply, GGM.ggmPunctureWord,
    GGM.padTo, GGM.child, GGM.selectChild, doubler]

/-- With `λ = 1` and `2 ^ 3` balls, a ball is longer than `λ` and is not padded, so the punctured
key holds three co-path seeds: `37` encoded bits, the bound `(4 λ + 6) · max λ 3 + 2 λ + 4 + 1`,
and more than the `17` of the same formula with `λ` in place of `max λ 3`. -/
example : (GGM.encSmallDomainProgKey
      ⟨GGM.ggmPunctureWord doubler [true] (GGM.padTo 1 [true, false, true]), [false],
        [false]⟩).length = (4 * 1 + 6) * max 1 3 + 2 * 1 + 4 + 1 ∧
    (4 * 1 + 6) * 1 + 2 * 1 + 4 + 1 < (4 * 1 + 6) * max 1 3 + 2 * 1 + 4 + 1 := by
  simp [GGM.encSmallDomainProgKey_apply, GGM.encPuncturedKeyWord_apply, GGM.ggmPunctureWord,
    GGM.padTo, GGM.child, GGM.selectChild, doubler]

end CslibFrontierTests.Crypto.ProgrammablePRFSmallDomain
