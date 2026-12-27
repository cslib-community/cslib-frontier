/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The sandwich lemma of the Shannon–McMillan–Breiman theorem

Cover and Thomas prove the Shannon–McMillan–Breiman theorem by sandwiching `-(1/n) log p(X₀ … Xₙ₋₁)`
between two ergodic averages ([CoverThomas2006], §16.8, pp. 644–649). The step that holds the
sandwich together is Lemma 16.8.3: a competing law can beat the true law of the first `n` letters
only by a subexponential factor, almost surely. Its proof uses nothing about the process: a
nonnegative random variable `Zₙ` with `E Zₙ ≤ 1` is below `(n + 1)²` from some point on almost
surely, by Markov's inequality and the Borel–Cantelli lemma, so `limsup (1/n) log Zₙ ≤ 0`.

This file proves that general step and the first half of Lemma 16.8.3, (16.197), in a form that
allows any random block `Yₙ` with countably many values and any competing sub-probability `qₙ`, in
place of the `k`-th order Markov approximation `pₖ`. The second half, (16.198), conditions on the
infinite past and is not stated here.

## Main results

* `Cslib.Probability.ae_eventually_lt_sq_of_lintegral_le_one`: if `E Zₙ ≤ 1` for all `n`, then
  almost surely `Zₙ < (n + 1)²` for all large `n` ([CoverThomas2006], (16.207)–(16.209)).
* `Cslib.Probability.ae_eventually_log_le_of_lintegral_le_one`: under the same hypothesis,
  almost surely `(1/n) log Zₙ ≤ ε` for all large `n`, for every `ε > 0`, that is,
  `limsup (1/n) log Zₙ ≤ 0` ((16.210)).
* `Cslib.Probability.ae_eventually_log_div_le`: **the sandwich lemma**, the first half of
  [CoverThomas2006] Lemma 16.8.3, (16.197): for a random block `Yₙ` with countably many values and a
  sub-probability `qₙ` on them, almost surely `(1/n) log (qₙ(Yₙ) / P(Yₙ = y)|_{y = Yₙ}) ≤ ε` for all
  large `n`, for every `ε > 0`.

## References

* [CoverThomas2006] T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed.,
  §16.8, pp. 644–649.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Cslib.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The thresholds `(n + 1)⁻²` have a finite sum. -/
private theorem tsum_inv_add_one_sq_ne_top : ∑' n : ℕ, (((n : ℝ≥0∞) + 1) ^ 2)⁻¹ ≠ ∞ := by
  have hs : Summable fun n : ℕ => (((n : NNReal) + 1) ^ 2)⁻¹ := by
    rw [← NNReal.summable_coe]
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    simpa only [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one, Nat.cast_add, Nat.cast_one] using this
  convert ENNReal.tsum_coe_ne_top_iff_summable.2 hs using 3 with n
  rw [ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_natCast,
    ENNReal.coe_one]

/-- **Markov's inequality and the Borel–Cantelli lemma** ([CoverThomas2006], (16.207)–(16.209)):
if every `Zₙ` has mean at most `1` (that is, each `Zₙ` is an e-variable for `P`, in the sense of
`Cslib.Probability.AnytimeValid.IsEVariable`), then almost surely `Zₙ < (n + 1)²` for all large
`n`. The source uses the thresholds `n²` for `n ≥ 1`; `(n + 1)²` also covers `n = 0`. -/
theorem ae_eventually_lt_sq_of_lintegral_le_one {Z : ℕ → Ω → ℝ≥0∞}
    (hZ : ∀ n, AEMeasurable (Z n) P) (h1 : ∀ n, ∫⁻ ω, Z n ω ∂P ≤ 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Z n ω < ((n : ℝ≥0∞) + 1) ^ 2 := by
  have hle : ∀ n : ℕ, P {ω | ((n : ℝ≥0∞) + 1) ^ 2 ≤ Z n ω} ≤ (((n : ℝ≥0∞) + 1) ^ 2)⁻¹ := fun n =>
    (meas_ge_le_lintegral_div (hZ n) (by positivity) (by simp)).trans
      ((ENNReal.div_le_div_right (h1 n) _).trans_eq (one_div _))
  have hsum : ∑' n : ℕ, P {ω | ((n : ℝ≥0∞) + 1) ^ 2 ≤ Z n ω} ≠ ∞ :=
    ne_top_of_le_ne_top tsum_inv_add_one_sq_ne_top (tsum_le_tsum hle)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  exact hω.mono fun n hn => not_le.1 hn

/-- `log (n + 1)² / n → 0`. -/
private theorem tendsto_log_sq_div :
    Tendsto (fun n : ℕ => Real.log (((n : ℝ) + 1) ^ 2) / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have h2 := h.const_mul 2
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply, pow_one, one_mul, Real.log_pow, Nat.cast_ofNat]
  ring

/-- **The sandwich bound** ([CoverThomas2006], (16.210)): if every `Zₙ` has mean at most `1`,
then almost surely `(1/n) log Zₙ ≤ ε` for all large `n`, for every `ε > 0`; that is,
`limsup (1/n) log Zₙ ≤ 0`. Here `log` is the natural logarithm `Real.log` of `Zₙ` read as a real
number, so a value `0` or `∞` contributes `0`; Cover and Thomas use `log₂`, which does not change
the bound `≤ 0`. -/
theorem ae_eventually_log_le_of_lintegral_le_one {Z : ℕ → Ω → ℝ≥0∞}
    (hZ : ∀ n, AEMeasurable (Z n) P) (h1 : ∀ n, ∫⁻ ω, Z n ω ∂P ≤ 1) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * Real.log (Z n ω).toReal ≤ ε := by
  filter_upwards [ae_eventually_lt_sq_of_lintegral_le_one hZ h1] with ω hω ε hε
  filter_upwards [hω, (tendsto_order.1 tendsto_log_sq_div).2 ε hε, eventually_ge_atTop 1]
    with n hn hlim hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hfin : Z n ω ≠ ∞ := ne_top_of_lt hn
  have hlt : (Z n ω).toReal < ((n : ℝ) + 1) ^ 2 := by
    have := (ENNReal.toReal_lt_toReal hfin (by simp)).2 hn
    rwa [ENNReal.toReal_pow, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast,
      ENNReal.toReal_one] at this
  have hlog : Real.log (Z n ω).toReal ≤ Real.log (((n : ℝ) + 1) ^ 2) := by
    rcases (ENNReal.toReal_nonneg (a := Z n ω)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg (by nlinarith)
    · exact Real.log_le_log hpos hlt.le
  rw [inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right hlog hn0.le).trans hlim.le

/-- **The sandwich lemma** ([CoverThomas2006], Lemma 16.8.3, (16.197), p. 648): let `Yₙ` be a
random block with countably many values and `qₙ` a sub-probability on those values. Then almost
surely `(1/n) log (qₙ(Yₙ) / P(Yₙ = y)|_{y = Yₙ}) ≤ ε` for all large `n`, for every `ε > 0`. The
source takes `Yₙ = (X₀, …, Xₙ₋₁)` and `qₙ` the `k`-th order Markov approximation `pₖ` of
(16.180), which is defined for `n ≥ k`; for `n < k` any sub-probability, such as the law of `Yₙ`
itself, may stand in. The proof, (16.199)–(16.202) and (16.207)–(16.210), uses only that `pₖ` has
total mass at most `1`. The finite measure keeps `P.real` of a fibre meaningful: on a fibre of
infinite measure it would read `0`. -/
theorem ae_eventually_log_div_le [IsFiniteMeasure P] {β : ℕ → Type*}
    [∀ n, MeasurableSpace (β n)] [∀ n, MeasurableSingletonClass (β n)] [∀ n, Countable (β n)]
    {Y : (n : ℕ) → Ω → β n} (hY : ∀ n, Measurable (Y n)) {q : (n : ℕ) → β n → ℝ≥0∞}
    (hq : ∀ n, ∑' y, q n y ≤ 1) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * Real.log ((q n (Y n ω)).toReal / P.real (Y n ⁻¹' {Y n ω})) ≤ ε := by
  set g : (n : ℕ) → β n → ℝ≥0∞ := fun n y => q n y / P (Y n ⁻¹' {y})
  -- (16.199)–(16.202): the likelihood ratio has mean at most `1`
  have h1 : ∀ n, ∫⁻ ω, g n (Y n ω) ∂P ≤ 1 := fun n => by
    rw [← lintegral_map (measurable_of_countable _) (hY n), lintegral_countable']
    refine (tsum_le_tsum fun y => ?_).trans (hq n)
    rw [Measure.map_apply (hY n) (measurableSet_singleton y)]
    rcases eq_or_ne (P (Y n ⁻¹' {y})) 0 with h0 | h0
    · simp [h0]
    · exact (ENNReal.div_mul_cancel h0 (measure_ne_top _ _)).le
  filter_upwards [ae_eventually_log_le_of_lintegral_le_one
    (fun n => ((measurable_of_countable (g n)).comp (hY n)).aemeasurable) h1] with ω hω ε hε
  refine (hω ε hε).mono fun n hn => ?_
  simpa only [Function.comp_apply, g, ENNReal.toReal_div, measureReal_def] using hn

end Cslib.Probability
