/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The CTR_DRBG reference design: `2^-44` after `2^40` requests

The reference design of #10769 runs CTR_DRBG with AES-256 (`|Block| = 2^128`, two-block keys,
so `|Key| = 2^256`) for `T = 2^40` requests, against an adversary making `q = 2^80` forward or
inverse cipher queries. Each AES call leaks one Gaussian trace whose means differ by at most `a`
for any two inputs, with noise variance at least `σ^2`, and each key is seen by at most six traces
(`Cslib.CtrDrbg.keySignal_const_le`). With `δ = 2^-85` per key, the bound of
`Cslib.CtrDrbg.closeTo_nextOutput_gaussian` is at most `2^-44` as soon as `6 a^2 / σ^2 ≤ 4`
(`Cslib.CtrDrbg.referenceDesign_closeTo`).

The numerics (`Cslib.CtrDrbg.referenceDesign_bound_le`) use only `exp 1 < 2.7182818286`
(`Real.exp_one_lt_d9`), so `exp 4 < 55`, and `norm_num` on rationals: the left side is about
`0.93 · 2^-44`. The dyadic `δ = 2^-85` stands in for the optimum `sqrt (q · e^4 / 2^256)`, about
`2^-85.115`. The per-key term it gives, `(e^4 / 64 + 1) · 2^-85 ≈ 1.853 · 2^-85`, is within `0.32%`
of the optimum `2 sqrt (q · e^4 / 2^256) = (e^2 / 4) · 2^-85 ≈ 1.847 · 2^-85`.

## Main results

* `Cslib.CtrDrbg.referenceDesign_bound_le`: the real inequality.
* `Cslib.CtrDrbg.referenceDesign_closeTo`: the next output of the reference design is
  `2^-44`-close to uniform.
-/

open MeasureTheory Cslib.Probability Real
open scoped ENNReal NNReal

public section

namespace Cslib.CtrDrbg

/-- `exp x < 55` for `x ≤ 4`, from `exp 1 < 2.7182818286`. -/
private theorem exp_le_55 {x : ℝ} (hx : x ≤ 4) : exp x ≤ 55 :=
  calc exp x ≤ exp 4 := exp_le_exp.2 hx
    _ = exp 1 ^ 4 := by rw [exp_one_pow]; norm_num
    _ ≤ 2.7182818286 ^ 4 := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 4
    _ ≤ 55 := by norm_num

/-- **The reference design's numbers.** With `T = 2^40` requests, `q = 2^80` cipher queries,
`|Block| = 2^128`, `δ = 2^-85` per key and at most `Ns ≤ 4` nats of signal per key, the bound of
`closeTo_nextOutput` is at most `2^-44`. -/
theorem referenceDesign_bound_le {Ns : ℝ} (hNs : Ns ≤ 4) :
    ((2 : ℝ) ^ 40 + 1) * ((2 : ℝ) ^ 80 * exp (Ns + log (1 / 2⁻¹ ^ 85)) / ((2 : ℝ) ^ 128) ^ 2 +
        2⁻¹ ^ 85) + ((2 ^ 40 + 1).choose 2 : ℝ) / ((2 : ℝ) ^ 128) ^ 2 +
      6 * 2 ^ 40 / 2 ^ 128 ≤ 2⁻¹ ^ 44 := by
  rw [exp_add, exp_log (by positivity)]
  calc _ ≤ ((2 : ℝ) ^ 40 + 1) * ((2 : ℝ) ^ 80 * (55 * (1 / 2⁻¹ ^ 85)) / ((2 : ℝ) ^ 128) ^ 2 +
        2⁻¹ ^ 85) + ((2 ^ 40 + 1).choose 2 : ℝ) / ((2 : ℝ) ^ 128) ^ 2 + 6 * 2 ^ 40 / 2 ^ 128 := by
        gcongr
        exact exp_le_55 hNs
    _ ≤ 2⁻¹ ^ 44 := by norm_num [Nat.choose_two_right]

/-- The `ℝ≥0∞` form of `referenceDesign_bound_le`, with the per-key exponents bounded. -/
private theorem referenceDesign_bound_le_ennreal {Ns : ℝ} (hNs : Ns ≤ 4)
    {ε : Fin (2 ^ 40 + 1) → ℝ} (hε : ∀ j, ε j ≤ Ns + log (1 / 2⁻¹ ^ 85)) :
    ∑ j, (((2 ^ 80 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (exp (ε j)) / ((2 ^ 128 : ℕ) : ℝ≥0∞) ^ 2 +
        ENNReal.ofReal (2⁻¹ ^ 85)) +
      ((2 ^ 40 + 1).choose 2 : ℕ) / ((2 ^ 128 : ℕ) : ℝ≥0∞) ^ 2 +
        6 * ((2 ^ 40 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (2⁻¹ ^ 44) := by
  set x : ℝ := (2 : ℝ) ^ 80 * exp (Ns + log (1 / 2⁻¹ ^ 85)) / ((2 : ℝ) ^ 128) ^ 2 + 2⁻¹ ^ 85
  have hpow (n : ℕ) : ((2 ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
    rw [← ENNReal.ofReal_natCast]; norm_num
  have hterm (j : Fin (2 ^ 40 + 1)) :
      ((2 ^ 80 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (exp (ε j)) / ((2 ^ 128 : ℕ) : ℝ≥0∞) ^ 2 +
        ENNReal.ofReal (2⁻¹ ^ 85) ≤ ENNReal.ofReal x := by
    rw [hpow, hpow, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [x]
    gcongr
    exact hε j
  calc _ ≤ ∑ _j : Fin (2 ^ 40 + 1), ENNReal.ofReal x +
        ENNReal.ofReal (((2 ^ 40 + 1).choose 2 : ℕ) / ((2 : ℝ) ^ 128) ^ 2) +
          ENNReal.ofReal (6 * 2 ^ 40 / 2 ^ 128) := by
        gcongr with j
        · exact hterm j
        · rw [hpow, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_div_of_pos (by positivity)]
        · rw [hpow, hpow, ← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_div_of_pos (by positivity)]
    _ = ENNReal.ofReal (((2 : ℝ) ^ 40 + 1) * x + ((2 ^ 40 + 1).choose 2 : ℝ) / ((2 : ℝ) ^ 128) ^ 2 +
          6 * 2 ^ 40 / 2 ^ 128) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          show ((2 ^ 40 + 1 : ℕ) : ℝ) = (2 : ℝ) ^ 40 + 1 by push_cast; ring]
    _ ≤ ENNReal.ofReal (2⁻¹ ^ 44) := ENNReal.ofReal_le_ofReal (referenceDesign_bound_le hNs)

variable {Block : Type} [Fintype Block] [DecidableEq Block] [Nonempty Block]

/-- **The reference design.** CTR_DRBG with a `2^128`-element block (AES-256), `T = 2^40` requests,
one Gaussian trace per AES call whose means differ by at most `a` in Euclidean norm, noise
variance at least `σsq > 0` with `6 a^2 / σsq ≤ 4`, any measurable quantizer, and any adversary
making at most `2^80` forward or inverse cipher queries: the next output is `2^-44`-close to a
uniform block. -/
theorem referenceDesign_closeTo (hB : Fintype.card Block = 2 ^ 128) {O α : Type}
    [MeasurableSpace O] [Countable O] [DiscreteMeasurableSpace O] (c : Counter Block) {d : ℕ}
    {μ : Fin (2 ^ 40) → Fin 4 → Call Block → Fin d → ℝ} {v : ℝ≥0} {σsq a : ℝ} (hσ : 0 < σsq)
    (hv : σsq ≤ v) (hμ : ∀ j i x x', ∑ k, (μ j i x k - μ j i x' k) ^ 2 ≤ a ^ 2)
    (hs : 6 * (a ^ 2 / σsq) ≤ 4) {Q : (Fin (2 ^ 40 * 4) → Fin d → ℝ) → O} (hQ : Measurable Q)
    (A : View (2 ^ 40) Block O → Block → ProbOracleComp (IdealCipher.Spec (Block × Block) Block) α)
    (hA : ∀ v ch, (A v ch).IsQueryBounded (2 ^ 80)) :
    CloseTo (nextOutput c (2 ^ 40) (gaussLeak c μ v Q) A true)
      (nextOutput c (2 ^ 40) (gaussLeak c μ v Q) A false) (ENNReal.ofReal (2⁻¹ ^ 44)) := by
  refine (closeTo_nextOutput_gaussian c hσ hv (a := fun _ _ => a) hμ hQ A hA
    (δ := 2⁻¹ ^ 85) (by positivity)).mono ?_
  rw [hB]
  refine referenceDesign_bound_le_ennreal hs fun j => ?_
  have h : keySignal (fun _ _ => a) j / σsq ≤ 6 * a ^ 2 / σsq :=
    div_le_div_of_nonneg_right (keySignal_const_le a j) hσ.le
  rw [mul_div_assoc] at h
  linarith

end Cslib.CtrDrbg
