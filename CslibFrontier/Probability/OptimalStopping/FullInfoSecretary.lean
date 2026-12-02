/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.OptimalStopping.Basic
public import CslibFrontier.Probability.OptimalStopping.Mixtures
public import CslibFrontier.Probability.OptimalStopping.Secretary
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# The full-information secretary problem

In the full-information secretary problem (Gilbert and Mosteller, 1966), `n` candidates have
independent `Uniform[0, 1)` qualities `X_0, …, X_{n-1}` observed sequentially. Upon observing
`X_i`, the decision maker irrevocably decides whether to hire candidate `i` (winning iff `X_i` is
the overall maximum) or reject and continue.

This module formalizes the exact Gilbert–Mosteller solution:

1. **Exact optimal thresholds `gmThreshold r`** (`r` remaining candidates after the current one):
   `gmThreshold 0 = 0`, and for `r ≥ 1`, `gmThreshold r ∈ [1/2, 1)` is the unique root of
   `∑_{j=1}^r (t^{-j} - 1) / j = 1` (`gmSum_gmThreshold`, `gmThreshold_strictMono`).
   In arrival time, the decision thresholds `gmThreshold (n - 1) > ⋯ > gmThreshold 0 = 0` are
   strictly decreasing, and `gmThresholdRule n` stops at the first record exceeding the current
   threshold.
2. **Backward-induction optimality**: defining the value function `gmValue` by
   `gmValue 0 m = 0` and
   `gmValue (r + 1) m = m * gmValue r m + ∫ y in m..1, max (y^r) (gmValue r y)`,
   every measurable stopping rule satisfies `winProb stop n ≤ gmValue n 0` (`winProb_le_gmValue`),
   and `gmThresholdRule n` attains equality (`winProb_gmThresholdRule`,
   `winProb_le_winProb_gmThresholdRule`).
3. **Closed-form formula and exact small-`n` values**:
   `gmValue n 0 = 1 / n + (1 / n) * ∑_{k=1}^{n-1} ∑_{j=1}^k (gmThreshold k)^{n - j} / (n - j)`
   (`gmValue_zero_eq_sum`), yielding `winProb (gmThresholdRule 1) 1 = 1`,
   `winProb (gmThresholdRule 2) 2 = 3 / 4`, and
   `winProb (gmThresholdRule 3) 3 = (293 + 48 * √6) / 600`.
4. **Monotonicity, Gilbert–Mosteller limit, and strict separation from no-information**:
   A minimum-deletion coupling proves `gmValue (n + 1) 0 ≤ gmValue n 0` for all `n ≥ 1`
   (`gmValue_zero_succ_le`). As `n → ∞`, `gmValue n 0` converges to the Gilbert–Mosteller constant
   `gilbertMostellerConst ≈ 0.580164…` (`tendsto_gmValue_zero`,
   `gilbertMostellerConst_le_gmValue_zero`), which is rigorously bracketed in
   `(58 / 100, 581 / 1000)` (`gilbertMostellerConst_gt_58_div_100`,
   `gilbertMostellerConst_lt_581_div_1000`). Consequently, for every `n ≥ 1`,
   `58 / 100 < winProb (gmThresholdRule n) n`, and for every `n ≥ 2` and every rank-based
   (no-information) rule `rule`, `Secretary.successProb rule n < winProb (gmThresholdRule n) n`
   (`secretary_successProb_lt_fullInfo`).

## Main definitions

* `Cslib.Probability.OptimalStopping.FullInfoSecretary.iidUniform`, `.Wins`, `.winProb`,
  `.MeasurableRule`: the i.i.d. `Uniform[0, 1)` model and measurable stopping rules.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmThreshold`, `.gmValue`,
  `.gmThresholdRule`: Gilbert–Mosteller optimal thresholds, backward-induction value, and rule.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmC`, `.gilbertMostellerConst`: the
  asymptotic threshold constant `c ≈ 0.804352…` and limiting win probability `≈ 0.580164…`.

## Main results

* `Cslib.Probability.OptimalStopping.FullInfoSecretary.winProb_gmThresholdRule`,
  `.winProb_le_winProb_gmThresholdRule`: exact optimality of the Gilbert–Mosteller threshold rule.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmValue_zero_eq_sum`: closed-form formula
  for the optimal win probability in terms of `gmThreshold`.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmValue_zero_succ_le`,
  `.tendsto_gmValue_zero`, `.gilbertMostellerConst_le_gmValue_zero`: monotonicity and convergence to
  `gilbertMostellerConst`.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gilbertMostellerConst_gt_58_div_100`,
  `.gilbertMostellerConst_lt_581_div_1000`, `.secretary_successProb_lt_fullInfo`: quantitative
  bounds and strict separation from the no-information secretary problem.

## References

* [J. P. Gilbert and F. Mosteller, *Recognizing the maximum of a sequence*][GilbertMosteller1966]
-/

public section

namespace Cslib.Probability.OptimalStopping.FullInfoSecretary

open MeasureTheory Filter Topology
open scoped ENNReal

/-! ### Model: i.i.d. `Uniform[0, 1)` observations and measurable stopping rules -/

/-- The i.i.d. `Uniform[0, 1)` product probability measure on `Fin n → ℝ`. -/
@[expose] noncomputable def iidUniform (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => unitUniform

instance isProbabilityMeasure_iidUniform (n : ℕ) : IsProbabilityMeasure (iidUniform n) := by
  unfold iidUniform
  infer_instance

/-- The stopping rule `stop` wins on the sequence `x : Fin n → ℝ` if it stops at some index
`i : Fin n` attaining the overall maximum of `x`. -/
@[expose] def Wins {n : ℕ} (stop : List ℝ → Bool) (x : Fin n → ℝ) : Prop :=
  ∃ i : Fin n, stopIndex stop [] (List.ofFn x) = some i.val ∧ ∀ j : Fin n, x j ≤ x i

/-- The probability that `stop` selects the maximum of `n` i.i.d. `Uniform[0, 1)` draws. -/
@[expose] noncomputable def winProb (stop : List ℝ → Bool) (n : ℕ) : ℝ :=
  (iidUniform n {x | Wins stop x}).toReal

/-- A deterministic stopping rule `stop : List ℝ → Bool` is measurable up to horizon `n` if each
round's decision is a measurable function of the prefix observed so far. -/
@[expose] def MeasurableRule (stop : List ℝ → Bool) (n : ℕ) : Prop :=
  ∀ k : Fin n, Measurable fun v : Fin (k.val + 1) → ℝ => stop (List.ofFn v).reverse

/-! ### Gilbert–Mosteller thresholds -/

private theorem sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ i ∈ Finset.range n, f (i + 1) := by
  rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) from by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1]

/-- The Gilbert–Mosteller threshold sum `S_r(x) = ∑_{j=1}^r (x^{-j} - 1) / j`. -/
@[expose] noncomputable def gmSum (r : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 r, ((x ^ j)⁻¹ - 1) / (j : ℝ)

private theorem gmSum_succ (r : ℕ) (x : ℝ) :
    gmSum (r + 1) x = gmSum r x + ((x ^ (r + 1))⁻¹ - 1) / ((r + 1 : ℕ) : ℝ) := by
  simpa [gmSum] using Finset.sum_Icc_succ_top (Nat.succ_pos r) fun j => ((x ^ j)⁻¹ - 1) / (j : ℝ)

private theorem gmSum_one_at (x : ℝ) : gmSum 1 x = x⁻¹ - 1 := by
  simp [gmSum]

private theorem gmSum_at_one (r : ℕ) : gmSum r 1 = 0 := by
  simp [gmSum]

private theorem gmSum_continuousOn (r : ℕ) : ContinuousOn (gmSum r) (Set.Ioi 0) :=
  continuousOn_finsetSum _ fun j _ =>
    (((continuousOn_pow j).inv₀ fun _ hx => pow_ne_zero j (ne_of_gt hx)).sub
      continuousOn_const).div_const _

private theorem gmSum_strictAntiOn {r : ℕ} (hr : 1 ≤ r) : StrictAntiOn (gmSum r) (Set.Ioi 0) := by
  intro a ha b hb hab
  refine Finset.sum_lt_sum (fun j hj => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩, ?_⟩
  · have hinv : (b ^ j)⁻¹ ≤ (a ^ j)⁻¹ :=
      inv_anti₀ (pow_pos ha j) (pow_le_pow_left₀ ha.le hab.le j)
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg j)
  · simp only [pow_one, Nat.cast_one, div_one]
    linarith [inv_strictAnti₀ ha hab]

private theorem one_le_gmSum_half {r : ℕ} (hr : 1 ≤ r) : 1 ≤ gmSum r (1 / 2) := by
  have hnn : ∀ j ∈ Finset.Icc 1 r, 0 ≤ (((1 / 2 : ℝ) ^ j)⁻¹ - 1) / (j : ℝ) := fun j _ =>
    div_nonneg (sub_nonneg.mpr ((one_le_inv₀ (by positivity)).mpr
      (pow_le_one₀ (by norm_num) (by norm_num)))) (Nat.cast_nonneg j)
  calc (1 : ℝ) = (((1 / 2 : ℝ) ^ 1)⁻¹ - 1) / ((1 : ℕ) : ℝ) := by norm_num
    _ ≤ gmSum r (1 / 2) := Finset.single_le_sum hnn (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)

private theorem exists_gmThreshold {r : ℕ} (hr : 1 ≤ r) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 1, gmSum r t = 1 :=
  intermediate_value_Icc' (by norm_num)
    ((gmSum_continuousOn r).mono fun _ hx => lt_of_lt_of_le (by norm_num) hx.1)
    ⟨by rw [gmSum_at_one]; norm_num, one_le_gmSum_half hr⟩

/-- The Gilbert–Mosteller optimal acceptance threshold when `r` candidates remain after the current
one: `gmThreshold 0 = 0`, and for `r ≥ 1`, `gmThreshold r ∈ [1 / 2, 1)` is the unique root of
`gmSum r t = 1`. -/
noncomputable def gmThreshold (r : ℕ) : ℝ :=
  if h : 1 ≤ r then (exists_gmThreshold h).choose else 0

theorem gmThreshold_zero : gmThreshold 0 = 0 := by
  simp [gmThreshold]

theorem gmSum_gmThreshold {r : ℕ} (hr : 1 ≤ r) : gmSum r (gmThreshold r) = 1 := by
  simp only [gmThreshold, hr, ↓reduceDIte]
  exact (exists_gmThreshold hr).choose_spec.2

theorem gmThreshold_mem_Ico {r : ℕ} (hr : 1 ≤ r) : gmThreshold r ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  simp only [gmThreshold, hr, ↓reduceDIte]
  obtain ⟨hmem, heq⟩ := (exists_gmThreshold hr).choose_spec
  refine ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h1 => ?_⟩
  rw [h1, gmSum_at_one] at heq
  norm_num at heq

theorem gmThreshold_nonneg (r : ℕ) : 0 ≤ gmThreshold r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [gmThreshold_zero]
  · linarith [(gmThreshold_mem_Ico hr).1]

theorem gmThreshold_lt_one (r : ℕ) : gmThreshold r < 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [gmThreshold_zero]
  · exact (gmThreshold_mem_Ico hr).2

private theorem gmThreshold_pos {r : ℕ} (hr : 1 ≤ r) : 0 < gmThreshold r :=
  lt_of_lt_of_le (by norm_num) (gmThreshold_mem_Ico hr).1

theorem gmThreshold_eq_of_gmSum {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : 0 < t)
    (hsum : gmSum r t = 1) : gmThreshold r = t :=
  (gmSum_strictAntiOn hr).injOn (gmThreshold_pos hr) ht (by rw [gmSum_gmThreshold hr, hsum])

theorem gmThreshold_one : gmThreshold 1 = 1 / 2 :=
  gmThreshold_eq_of_gmSum (le_refl 1) (by norm_num) (by rw [gmSum_one_at]; norm_num)

theorem gmThreshold_two : gmThreshold 2 = (1 + Real.sqrt 6) / 5 := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < (1 + Real.sqrt 6) / 5 := by positivity
  refine gmThreshold_eq_of_gmSum (by omega) hpos ?_
  rw [gmSum_succ, gmSum_one_at]
  norm_num only
  field_simp [hpos.ne']
  nlinarith [hsq6]

theorem gmThreshold_strictMono : StrictMono gmThreshold := by
  refine strictMono_nat_of_lt_succ fun r => ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [gmThreshold_zero, gmThreshold_one]; norm_num
  · have htr := gmThreshold_mem_Ico hr
    have hpos_r := gmThreshold_pos hr
    have h1_lt_inv : 1 < (gmThreshold r ^ (r + 1))⁻¹ :=
      (one_lt_inv₀ (pow_pos hpos_r _)).mpr (pow_lt_one₀ hpos_r.le htr.2 (Nat.succ_ne_zero r))
    rw [← (gmSum_strictAntiOn (Nat.succ_pos r)).lt_iff_gt (gmThreshold_pos (Nat.succ_pos r)) hpos_r,
      gmSum_gmThreshold (Nat.succ_pos r), gmSum_succ, gmSum_gmThreshold hr]
    linarith [div_pos (sub_pos.mpr h1_lt_inv) (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ))]

/-! ### Backward-induction value function and polynomial representation -/

/-- The polynomial `P_r(x) = ∑_{j=1}^r (x^{r-j} - x^r) / j = x^r · gmSum r x`, which coincides
with `gmValue r x` on `[gmThreshold (r - 1), 1]`. -/
private noncomputable def gmPoly (r : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 r, (1 / (j : ℝ)) * (x ^ (r - j) - x ^ r)

private theorem gmPoly_succ (r : ℕ) (x : ℝ) :
    gmPoly (r + 1) x = x * gmPoly r x + (1 - x ^ (r + 1)) / ((r + 1 : ℕ) : ℝ) := by
  unfold gmPoly
  rw [Finset.sum_Icc_succ_top (Nat.succ_pos r), Finset.mul_sum, Nat.sub_self, pow_zero]
  have hsum : ∑ j ∈ Finset.Icc 1 r, (1 / (j : ℝ)) * (x ^ (r + 1 - j) - x ^ (r + 1)) =
      ∑ j ∈ Finset.Icc 1 r, x * ((1 / (j : ℝ)) * (x ^ (r - j) - x ^ r)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show r + 1 - j = (r - j) + 1 by have := (Finset.mem_Icc.mp hj).2; omega, pow_succ, pow_succ]
    ring
  rw [hsum]; ring

private theorem gmPoly_eq_pow_mul_gmSum (r : ℕ) {x : ℝ} (hx : x ≠ 0) :
    gmPoly r x = x ^ r * gmSum r x := by
  unfold gmPoly gmSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hpow : x ^ r = x ^ (r - j) * x ^ j := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.mp hj).2]
  have hne : x ^ j ≠ 0 := pow_ne_zero j hx
  conv_rhs => rw [hpow]
  field_simp [hne]; rw [hpow]; ring

/-- The backward-induction optimal win probability `V_r(m)` when `r` observations remain and the
running maximum of past observations is `m ∈ [0, 1]`. -/
@[expose] noncomputable def gmValue : ℕ → ℝ → ℝ
  | 0, _ => 0
  | r + 1, m => m * gmValue r m + ∫ y in m..1, max (y ^ r) (gmValue r y)

/-- The Gilbert–Mosteller optimal stopping rule for `n` candidates: stop at arrival `i` (after
seeing `past` of length `i < n`) iff the current candidate `x` is a running maximum (`∀ y ∈ past,
y ≤ x`) and exceeds the threshold `gmThreshold (n - 1 - i)`. -/
@[expose] noncomputable def gmThresholdRule (n : ℕ) : List ℝ → Bool
  | [] => false
  | x :: past =>
      decide (past.length < n ∧ (∀ y ∈ past, y ≤ x) ∧ gmThreshold (n - 1 - past.length) ≤ x)

private theorem gmValue_succ_eq_gmPoly_of {r : ℕ}
    (hpoly_r : ∀ m, gmThreshold r ≤ m → m ≤ 1 → gmValue r m = gmPoly r m)
    (hiff_r : ∀ m ∈ Set.Icc (0 : ℝ) 1, gmValue r m ≤ m ^ r ↔ gmThreshold r ≤ m)
    {m : ℝ} (htm : gmThreshold r ≤ m) (hm1 : m ≤ 1) :
    gmValue (r + 1) m = gmPoly (r + 1) m := by
  have hm0 : 0 ≤ m := (gmThreshold_nonneg r).trans htm
  simp only [gmValue, hpoly_r m htm hm1, gmPoly_succ]
  congr 1
  have hcongr : ∫ y in m..1, max (y ^ r) (gmValue r y) = ∫ y in m..1, y ^ r :=
    intervalIntegral.integral_congr fun y hy => by
      rw [Set.uIcc_of_le hm1] at hy
      exact max_eq_left ((hiff_r y ⟨hm0.trans hy.1, hy.2⟩).mpr (htm.trans hy.1))
  rw [hcongr, integral_pow, one_pow]; push_cast; rfl

private theorem gmValue_props (r : ℕ) :
    ContinuousOn (gmValue r) (Set.Icc 0 1) ∧
    AntitoneOn (gmValue r) (Set.Icc 0 1) ∧
    (∀ m ∈ Set.Icc (0 : ℝ) 1, 0 ≤ gmValue r m) ∧
    gmValue r 1 = 0 ∧
    (∀ m, gmThreshold r ≤ m → m ≤ 1 → gmValue r m = gmPoly r m) ∧
    (∀ m ∈ Set.Icc (0 : ℝ) 1, gmValue r m ≤ m ^ r ↔ gmThreshold r ≤ m) := by
  induction r with
  | zero =>
    exact ⟨continuousOn_const, antitoneOn_const, fun _ _ => le_rfl, rfl,
      fun _ _ _ => by simp [gmValue, gmPoly], fun m hm => by simp [gmValue, gmThreshold_zero, hm.1]⟩
  | succ r ih =>
    rcases ih with ⟨hcont_r, hanti_r, hnn_r, hone_r, hpoly_r, hiff_r⟩
    have hmax_cont : ContinuousOn (fun y : ℝ => max (y ^ r) (gmValue r y)) (Set.Icc 0 1) :=
      (continuousOn_pow r).sup hcont_r
    have hmax_int : ∀ a b, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
        IntervalIntegrable (fun y : ℝ => max (y ^ r) (gmValue r y)) volume a b := fun _ _ ha hb =>
      (hmax_cont.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
    have hmax_intOn : IntegrableOn (fun y : ℝ => max (y ^ r) (gmValue r y)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact hmax_cont.integrableOn_Icc
    have hcont : ContinuousOn (gmValue (r + 1)) (Set.Icc 0 1) :=
      (continuousOn_id.mul hcont_r).add <| by
        simpa only [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
          intervalIntegral.continuousOn_primitive_interval_left hmax_intOn
    have hanti : AntitoneOn (gmValue (r + 1)) (Set.Icc 0 1) := by
      intro m₁ hm₁ m₂ hm₂ hle
      simp only [gmValue]
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hmax_int m₁ m₂ hm₁ hm₂) (hmax_int m₂ 1 hm₂ ⟨zero_le_one, le_rfl⟩)).symm
      have hlb : (m₂ - m₁) * gmValue r m₂ ≤ ∫ y in m₁..m₂, max (y ^ r) (gmValue r y) := by
        simpa using intervalIntegral.integral_mono_on hle intervalIntegrable_const
          (hmax_int m₁ m₂ hm₁ hm₂) fun y hy =>
            (hanti_r ⟨hm₁.1.trans hy.1, hy.2.trans hm₂.2⟩ hm₂ hy.2).trans (le_max_right _ _)
      nlinarith [hanti_r hm₁ hm₂ hle, hm₁.1]
    have hnn : ∀ m ∈ Set.Icc (0 : ℝ) 1, 0 ≤ gmValue (r + 1) m := fun m hm =>
      add_nonneg (mul_nonneg hm.1 (hnn_r m hm)) <|
        intervalIntegral.integral_nonneg hm.2 fun y hy =>
          (hnn_r y ⟨hm.1.trans hy.1, hy.2⟩).trans (le_max_right _ _)
    have hone : gmValue (r + 1) 1 = 0 := by simp [gmValue, hone_r]
    have hpoly_from_tr : ∀ m, gmThreshold r ≤ m → m ≤ 1 → gmValue (r + 1) m = gmPoly (r + 1) m :=
      fun _ htm hm1 => gmValue_succ_eq_gmPoly_of hpoly_r hiff_r htm hm1
    have hpoly : ∀ m, gmThreshold (r + 1) ≤ m → m ≤ 1 → gmValue (r + 1) m = gmPoly (r + 1) m :=
      fun m hm hm1 =>
        hpoly_from_tr m ((gmThreshold_strictMono (Nat.lt_succ_self r)).le.trans hm) hm1
    have hiff : ∀ m ∈ Set.Icc (0 : ℝ) 1,
        gmValue (r + 1) m ≤ m ^ (r + 1) ↔ gmThreshold (r + 1) ≤ m := by
      intro m hm
      have htr1_pos := gmThreshold_pos (Nat.succ_pos r)
      constructor
      · intro hle
        by_contra hlt
        push Not at hlt
        rcases eq_or_lt_of_le hm.1 with rfl | hmpos
        · have hlb : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ gmValue (r + 1) 0 := by
            simp only [gmValue, zero_mul, zero_add]
            have hpow : ∫ y in (0 : ℝ)..1, y ^ r = 1 / ((r + 1 : ℕ) : ℝ) := by
              rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero r), sub_zero]; push_cast; rfl
            rw [← hpow]
            exact intervalIntegral.integral_mono_on zero_le_one
              ((continuous_pow r).intervalIntegrable 0 1)
              (hmax_int 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
              fun y _ => le_max_left _ _
          have hpos : (0 : ℝ) < 1 / ((r + 1 : ℕ) : ℝ) := by positivity
          simp only [zero_pow (Nat.succ_ne_zero r)] at hle
          linarith
        · set u := max m (gmThreshold r)
          have hu_pos : 0 < u := lt_of_lt_of_le hmpos (le_max_left _ _)
          have hu_lt : u < gmThreshold (r + 1) :=
            max_lt hlt (gmThreshold_strictMono (Nat.lt_succ_self r))
          have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨hu_pos.le, (hu_lt.trans (gmThreshold_lt_one _)).le⟩
          have hsum_gt : 1 < gmSum (r + 1) u := by
            rw [← gmSum_gmThreshold (Nat.succ_pos r)]
            exact gmSum_strictAntiOn (Nat.succ_pos r) hu_pos htr1_pos hu_lt
          have hV_u : u ^ (r + 1) < gmValue (r + 1) u := by
            rw [hpoly_from_tr u (le_max_right _ _) hu_Icc.2,
              gmPoly_eq_pow_mul_gmSum (r + 1) hu_pos.ne']
            nlinarith [pow_pos hu_pos (r + 1)]
          have hpow_le := pow_le_pow_left₀ hm.1 (le_max_left m (gmThreshold r)) (r + 1)
          have hV_le := hanti hm hu_Icc (le_max_left m (gmThreshold r))
          linarith
      · intro hge
        have hmpos : 0 < m := lt_of_lt_of_le htr1_pos hge
        rw [hpoly m hge hm.2, gmPoly_eq_pow_mul_gmSum (r + 1) hmpos.ne']
        have hsum_le : gmSum (r + 1) m ≤ 1 := by
          rw [← gmSum_gmThreshold (Nat.succ_pos r)]
          exact (gmSum_strictAntiOn (Nat.succ_pos r)).antitoneOn htr1_pos hmpos hge
        nlinarith [pow_nonneg hm.1 (r + 1)]
    exact ⟨hcont, hanti, hnn, hone, hpoly, hiff⟩

private theorem gmValue_continuousOn (r : ℕ) : ContinuousOn (gmValue r) (Set.Icc 0 1) :=
  (gmValue_props r).1

private theorem gmValue_antitoneOn (r : ℕ) : AntitoneOn (gmValue r) (Set.Icc 0 1) :=
  (gmValue_props r).2.1

theorem gmValue_nonneg (r : ℕ) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ gmValue r m :=
  (gmValue_props r).2.2.1 m hm

theorem gmValue_one (r : ℕ) : gmValue r 1 = 0 :=
  (gmValue_props r).2.2.2.1

private theorem gmValue_eq_gmPoly (r : ℕ) {m : ℝ} (htm : gmThreshold r ≤ m) (hm1 : m ≤ 1) :
    gmValue r m = gmPoly r m :=
  (gmValue_props r).2.2.2.2.1 m htm hm1

private theorem gmValue_succ_eq_gmPoly (r : ℕ) {m : ℝ} (htm : gmThreshold r ≤ m) (hm1 : m ≤ 1) :
    gmValue (r + 1) m = gmPoly (r + 1) m :=
  gmValue_succ_eq_gmPoly_of (fun _ => gmValue_eq_gmPoly r) (gmValue_props r).2.2.2.2.2 htm hm1

theorem gmValue_le_pow_iff (r : ℕ) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    gmValue r m ≤ m ^ r ↔ gmThreshold r ≤ m :=
  (gmValue_props r).2.2.2.2.2 m hm

/-! ### Backward-induction optimality of `gmThresholdRule` -/

/-- Auxiliary win event from a fixed past history `past` (most recent first) and `r` remaining
observations `x : Fin r → ℝ`. -/
private def WinsFrom (stop : List ℝ → Bool) (past : List ℝ) {r : ℕ} (x : Fin r → ℝ) : Prop :=
  ∃ i : Fin r, stopIndex stop past (List.ofFn x) = some i.val ∧
    (∀ y ∈ past, y ≤ x i) ∧ ∀ j : Fin r, x j ≤ x i

private theorem winsFrom_nil_iff {n : ℕ} (stop : List ℝ → Bool) (x : Fin n → ℝ) :
    WinsFrom stop [] x ↔ Wins stop x := by
  simp [WinsFrom, Wins]

/-- Measurability of `stop` on the remaining `r` steps starting from a fixed past history `past`. -/
private def MeasurableRuleFrom (stop : List ℝ → Bool) (past : List ℝ) (r : ℕ) : Prop :=
  ∀ k : Fin r, Measurable fun v : Fin (k.val + 1) → ℝ => stop ((List.ofFn v).reverse ++ past)

private theorem measurableRuleFrom_nil {stop : List ℝ → Bool} {n : ℕ}
    (h : MeasurableRule stop n) : MeasurableRuleFrom stop [] n := by
  intro k
  simpa using h k

private theorem measurable_decide_of_measurableSet {α : Type*} [MeasurableSpace α]
    {P : α → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x}) :
    Measurable fun x => decide (P x) :=
  measurable_to_countable' fun b => by
    cases b
    · simpa [Set.preimage, Set.compl_def] using hP.compl
    · simpa [Set.preimage] using hP

private theorem measurableRuleFrom_cons {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    (h : MeasurableRuleFrom stop past (r + 1)) (y : ℝ) :
    MeasurableRuleFrom stop (y :: past) r := by
  intro k
  have hmap : Measurable (fun v : Fin (k.val + 1) → ℝ => Fin.cons (α := fun _ => ℝ) y v) :=
    measurable_pi_iff.mpr fun i => i.cases measurable_const measurable_pi_apply
  have heq : (fun v : Fin (k.val + 1) → ℝ => stop ((List.ofFn v).reverse ++ (y :: past))) =
      (fun v => stop ((List.ofFn v).reverse ++ past)) ∘
        (fun v : Fin (k.val + 1) → ℝ => Fin.cons (α := fun _ => ℝ) y v) := by
    funext v; simp [Function.comp_apply, List.ofFn_succ, List.reverse_cons]
  rw [heq]
  exact (h ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).comp hmap

private theorem measurableRuleFrom_of_measurableRule {stop : List ℝ → Bool} {n : ℕ}
    (h : MeasurableRule stop n) :
    ∀ (past : List ℝ) (r : ℕ), past.length + r = n → MeasurableRuleFrom stop past r
  | [], r, hlen => by
      have hr : r = n := by simpa using hlen
      subst hr; exact measurableRuleFrom_nil h
  | y :: past, r, hlen =>
      measurableRuleFrom_cons
        (measurableRuleFrom_of_measurableRule h past (r + 1) (by simp at hlen; omega)) y

private theorem stopIndex_eq_some_iff {α : Type*} (stop : List α → Bool) :
    ∀ (m : ℕ) (p xs : List α), m < xs.length →
      (stopIndex stop p xs = some m ↔
        (∀ j < m, stop ((xs.take (j + 1)).reverse ++ p) = false) ∧
        stop ((xs.take (m + 1)).reverse ++ p) = true)
  | _, _, [], h => by simp at h
  | 0, p, a :: tl, _ => by
      simp only [stopIndex, List.take_succ_cons, List.take_zero, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append]
      cases stop (a :: p) <;> simp [Option.map_eq_some_iff]
  | m + 1, p, a :: tl, h => by
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at h
      simp only [stopIndex]
      cases hst : stop (a :: p)
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
          Nat.add_right_cancel_iff, exists_eq_right, stopIndex_eq_some_iff stop m (a :: p) tl h]
        refine ⟨fun ⟨hall, htrue⟩ => ⟨fun j hj => ?_, by
            simpa [List.take_succ_cons, List.reverse_cons] using htrue⟩,
          fun ⟨hall, htrue⟩ => ⟨fun j hj => by
            simpa [List.take_succ_cons, List.reverse_cons] using hall (j + 1) (Nat.succ_lt_succ hj),
            by simpa [List.take_succ_cons, List.reverse_cons] using htrue⟩⟩
        cases j with
        | zero => simpa using hst
        | succ j =>
          simpa [List.take_succ_cons, List.reverse_cons] using hall j (Nat.lt_of_succ_lt_succ hj)
      · simp only [↓reduceIte, Option.some.injEq, Nat.zero_ne_add_one, false_iff, not_and]
        intro hall
        have h0 := hall 0 (Nat.succ_pos m)
        simp [hst] at h0

private theorem list_take_ofFn {α : Type*} {n m : ℕ} (h : m ≤ n) (x : Fin n → α) :
    (List.ofFn x).take m = List.ofFn fun i : Fin m => x ⟨i.val, lt_of_lt_of_le i.isLt h⟩ :=
  List.ext_getElem (by simp [h]) fun j _ _ => by simp

private theorem measurable_stop_step {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    (h : MeasurableRuleFrom stop past r) (k : Fin r) :
    Measurable fun x : Fin r → ℝ =>
      stop (((List.ofFn x).take (k.val + 1)).reverse ++ past) := by
  have heq : (fun x : Fin r → ℝ => stop (((List.ofFn x).take (k.val + 1)).reverse ++ past)) =
      (fun v : Fin (k.val + 1) → ℝ => stop ((List.ofFn v).reverse ++ past)) ∘
        (fun (x : Fin r → ℝ) (i : Fin (k.val + 1)) =>
          x ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩) := by
    funext x; simp only [Function.comp_apply, list_take_ofFn (Nat.succ_le_of_lt k.isLt)]
  rw [heq]
  exact (h k).comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

private theorem measurableSet_winsFrom {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    (h : MeasurableRuleFrom stop past r) :
    MeasurableSet {x : Fin r → ℝ | WinsFrom stop past x} := by
  have hset : {x : Fin r → ℝ | WinsFrom stop past x} =
      ⋃ i : Fin r,
        ((⋂ j : {j : Fin r // j.val < i.val},
            {x : Fin r → ℝ |
              stop (((List.ofFn x).take (j.val.val + 1)).reverse ++ past) = false}) ∩
         {x : Fin r → ℝ | stop (((List.ofFn x).take (i.val + 1)).reverse ++ past) = true} ∩
         (⋂ y : {y : ℝ // y ∈ past}, {x : Fin r → ℝ | y.val ≤ x i}) ∩
         (⋂ j : Fin r, {x : Fin r → ℝ | x j ≤ x i})) := by
    ext x
    simp only [Set.mem_ofPred_eq, WinsFrom, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Subtype.forall]
    refine exists_congr fun i => ?_
    rw [stopIndex_eq_some_iff stop i.val past (List.ofFn x) (by simp)]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨⟨fun j hj => h1 j.val hj, h2⟩, h3⟩, h4⟩,
      fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨fun j hj => h1 ⟨j, lt_trans hj i.isLt⟩ hj, h2⟩, h3, h4⟩⟩
  rw [hset]
  refine MeasurableSet.iUnion fun i => ?_
  refine (((MeasurableSet.iInter fun j => ?_).inter ?_).inter
    (MeasurableSet.iInter fun _ => ?_)).inter (MeasurableSet.iInter fun j => ?_)
  · exact (measurable_stop_step h j.val) (measurableSet_singleton false)
  · exact (measurable_stop_step h i) (measurableSet_singleton true)
  · exact measurableSet_le measurable_const (measurable_pi_apply i)
  · exact measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

theorem measurableRule_gmThresholdRule (n : ℕ) : MeasurableRule (gmThresholdRule n) n := by
  intro k
  have hrew : (fun v : Fin (k.val + 1) → ℝ => gmThresholdRule n (List.ofFn v).reverse) =
      fun v => decide ((∀ j : Fin k.val, v j.castSucc ≤ v (Fin.last k.val)) ∧
        gmThreshold (n - 1 - k.val) ≤ v (Fin.last k.val)) := by
    funext v
    have hrev : (List.ofFn v).reverse =
        v (Fin.last k.val) :: (List.ofFn (fun j : Fin k.val => v j.castSucc)).reverse := by
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]; rfl
    rw [hrev, gmThresholdRule]
    simp only [List.length_reverse, List.length_ofFn, k.isLt, true_and, List.mem_reverse,
      List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  rw [hrew]
  refine measurable_decide_of_measurableSet ?_
  have hset : {v : Fin (k.val + 1) → ℝ |
      (∀ j : Fin k.val, v j.castSucc ≤ v (Fin.last k.val)) ∧
        gmThreshold (n - 1 - k.val) ≤ v (Fin.last k.val)} =
      (⋂ j : Fin k.val, {v | v j.castSucc ≤ v (Fin.last k.val)}) ∩
        {v | gmThreshold (n - 1 - k.val) ≤ v (Fin.last k.val)} := by ext v; simp
  rw [hset]
  exact (MeasurableSet.iInter fun j =>
    measurableSet_le (measurable_pi_apply j.castSucc) (measurable_pi_apply (Fin.last k.val))).inter
    (measurableSet_le measurable_const (measurable_pi_apply (Fin.last k.val)))

private theorem iidUniform_all_le (r : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    iidUniform r {x : Fin r → ℝ | ∀ j : Fin r, x j ≤ y} = ENNReal.ofReal (y ^ r) := by
  have hset : {x : Fin r → ℝ | ∀ j : Fin r, x j ≤ y} = Set.univ.pi fun _ : Fin r => Set.Iic y := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iic]
  have h1 : unitUniform (Set.Iic y) = ENNReal.ofReal y := by
    rw [unitUniform, Measure.restrict_congr_set Ico_ae_eq_Icc,
      Measure.restrict_apply measurableSet_Iic,
      show Set.Iic y ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 y from by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hy.2⟩⟩,
      Real.volume_Icc, sub_zero]
  rw [hset, iidUniform, Measure.pi_pi]
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hy.1]

-- Use open intervals for the sections of the Tonelli domain. Endpoints have zero volume.
private theorem ofReal_intervalIntegral_eq_lintegral {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hint : IntervalIntegrable f volume a b)
    (hnn : ∀ w ∈ Set.Ioc a b, 0 ≤ f w) :
    ENNReal.ofReal (∫ w in a..b, f w) = ∫⁻ w in Set.Ioo a b, ENNReal.ofReal (f w) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hab]
  refine ofReal_integral_eq_lintegral_ofReal hint.1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  exact hnn w hw

private theorem foldl_max_le_iff (l : List ℝ) (a x : ℝ) :
    l.foldl max a ≤ x ↔ a ≤ x ∧ ∀ y ∈ l, y ≤ x := by
  induction l generalizing a with
  | nil => simp
  | cons y tl ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]; tauto

private theorem list_max_mem_Icc (past : List ℝ) (hpast : ∀ y ∈ past, y ∈ Set.Icc (0 : ℝ) 1) :
    past.foldl max 0 ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ x : ℝ, 0 ≤ x → ((∀ y ∈ past, y ≤ x) ↔ past.foldl max 0 ≤ x) := by
  have hle1 : past.foldl max 0 ≤ 1 :=
    (foldl_max_le_iff past 0 1).mpr ⟨zero_le_one, fun y hy => (hpast y hy).2⟩
  have hge0 : 0 ≤ past.foldl max 0 := ((foldl_max_le_iff past 0 _).mp le_rfl).1
  exact ⟨⟨hge0, hle1⟩, fun x hx => by simp [foldl_max_le_iff, hx]⟩

private theorem lintegral_unitUniform_gmStep (r : ℕ) {m : ℝ} (hmIcc : m ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ y, ENNReal.ofReal (if y < m then gmValue r m else max (y ^ r) (gmValue r y))
        ∂unitUniform =
      ENNReal.ofReal (gmValue (r + 1) m) := by
  rw [unitUniform, ← lintegral_add_compl _ (measurableSet_Iio (a := m)),
    Measure.restrict_restrict measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio.compl]
  have hL_inter : Set.Iio m ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 m := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, lt_of_lt_of_le h2 hmIcc.2⟩⟩
  have hR_inter : (Set.Iio m)ᶜ ∩ Set.Ico (0 : ℝ) 1 = Set.Ico m 1 := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Iio, not_lt, Set.mem_Ico]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hmIcc.1.trans h1, h2⟩⟩
  rw [hL_inter, hR_inter]
  have hL : ∫⁻ y in Set.Ico (0 : ℝ) m,
        ENNReal.ofReal (if y < m then gmValue r m else max (y ^ r) (gmValue r y)) =
      ENNReal.ofReal (m * gmValue r m) := by
    rw [setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal (gmValue r m)) measurableSet_Ico
        fun y hy => by simp only [hy.2, ↓reduceIte],
      setLIntegral_const, Real.volume_Ico, sub_zero,
      ← ENNReal.ofReal_mul (gmValue_nonneg r hmIcc), mul_comm]
  have hR : ∫⁻ y in Set.Ico m 1,
        ENNReal.ofReal (if y < m then gmValue r m else max (y ^ r) (gmValue r y)) =
      ENNReal.ofReal (∫ y in m..1, max (y ^ r) (gmValue r y)) := by
    rw [setLIntegral_congr_fun (g := fun y => ENNReal.ofReal (max (y ^ r) (gmValue r y)))
        measurableSet_Ico fun y hy => by simp only [not_lt.mpr hy.1, ↓reduceIte],
      setLIntegral_congr Ioo_ae_eq_Ico.symm]
    refine (ofReal_intervalIntegral_eq_lintegral hmIcc.2 ?_ fun y hy =>
      (gmValue_nonneg r ⟨hmIcc.1.trans hy.1.le, hy.2⟩).trans (le_max_right _ _)).symm
    exact (((continuousOn_pow r).sup (gmValue_continuousOn r)).mono
      (Set.uIcc_subset_Icc hmIcc ⟨zero_le_one, le_rfl⟩)).intervalIntegrable
  rw [hL, hR, ← ENNReal.ofReal_add (mul_nonneg hmIcc.1 (gmValue_nonneg r hmIcc))
    (intervalIntegral.integral_nonneg hmIcc.2 fun y hy =>
      (gmValue_nonneg r ⟨hmIcc.1.trans hy.1, hy.2⟩).trans (le_max_right _ _))]
  rfl

private theorem list_max_cons {past : List ℝ} (hpast : ∀ z ∈ past, z ∈ Set.Icc (0 : ℝ) 1)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (y :: past).foldl max 0 = max (past.foldl max 0) y := by
  refine le_antisymm ?_ ?_
  · rw [foldl_max_le_iff]
    refine ⟨le_max_of_le_left (list_max_mem_Icc past hpast).1.1, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact le_max_right _ _
    · exact (((foldl_max_le_iff past 0 _).mp le_rfl).2 z hz').trans (le_max_left _ _)
  · have h := (foldl_max_le_iff (y :: past) 0 _).mp le_rfl
    exact max_le ((foldl_max_le_iff past 0 _).mpr
      ⟨h.1, fun z hz => h.2 z (List.mem_cons_of_mem y hz)⟩) (h.2 y List.mem_cons_self)

private theorem winsFrom_cons_of_stop_true {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    {y : ℝ} (hst : stop (y :: past) = true) (hy : ∀ z ∈ past, z ≤ y) :
    {tail : Fin r → ℝ | WinsFrom stop past (Fin.cons y tail)} =
      {tail : Fin r → ℝ | ∀ j : Fin r, tail j ≤ y} := by
  ext tail
  simp only [Set.mem_ofPred_eq, WinsFrom]
  have hstop0 : stopIndex stop past (List.ofFn (Fin.cons y tail)) = some 0 := by
    simp only [List.ofFn_succ, Fin.cons_zero, stopIndex, hst, ↓reduceIte]
  refine ⟨fun ⟨i, hi, _, hall⟩ => ?_, fun hall => ⟨0, hstop0, hy,
    fun j => j.cases le_rfl fun j => by simpa using hall j⟩⟩
  rw [hstop0] at hi
  obtain rfl : i = 0 := Fin.ext (Option.some.inj hi).symm
  exact fun j => by simpa using hall j.succ

private theorem winsFrom_cons_of_stop_false {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    {y : ℝ} (hst : stop (y :: past) = false) :
    {tail : Fin r → ℝ | WinsFrom stop past (Fin.cons y tail)} =
      {tail : Fin r → ℝ | WinsFrom stop (y :: past) tail} := by
  ext tail
  simp only [Set.mem_ofPred_eq, WinsFrom]
  constructor
  · rintro ⟨i, hsi, hpast_le, htail_le⟩
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, stopIndex, hst,
      Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hsi
    obtain ⟨k, hk, hki⟩ := hsi
    obtain ⟨j, rfl⟩ :=
      Fin.exists_succ_eq.mpr (show i ≠ 0 from fun h0 => by rw [h0] at hki; simp at hki)
    obtain rfl : k = j.val := Nat.succ.inj hki
    refine ⟨j, hk, fun z hz => ?_, fun l => by simpa using htail_le l.succ⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · simpa using htail_le 0
    · simpa using hpast_le z hz'
  · rintro ⟨j, hsj, hpast_le, htail_le⟩
    refine ⟨j.succ, by simp [List.ofFn_succ, stopIndex, hst, hsj],
      fun z hz => hpast_le z (List.mem_cons_of_mem y hz),
      fun l => l.cases (by simpa using hpast_le y List.mem_cons_self) (by simpa using htail_le ·)⟩

private theorem iidUniform_succ_eq_prod {n : ℕ} (k : Fin (n + 1)) (S : Set (Fin (n + 1) → ℝ)) :
    iidUniform (n + 1) S =
      (unitUniform.prod (iidUniform n))
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm ⁻¹' S) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
  have h1 : iidUniform (n + 1) S = Measure.map e (iidUniform (n + 1)) (e.symm ⁻¹' S) := by
    rw [e.map_apply]; congr 1; ext x; simp
  rw [h1, iidUniform, (measurePreserving_piFinSuccAbove (fun _ => unitUniform) k).map_eq]
  rfl

-- Disintegrate the win event by revealing the next observation.
private theorem iidUniform_succ_winsFrom {stop : List ℝ → Bool} {past : List ℝ} {r : ℕ}
    (hmeas : MeasurableRuleFrom stop past (r + 1)) :
    iidUniform (r + 1) {x | WinsFrom stop past x} =
      ∫⁻ y, iidUniform r {tail | WinsFrom stop past (Fin.cons y tail)} ∂unitUniform := by
  rw [iidUniform_succ_eq_prod 0, Measure.prod_apply
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).symm.measurable
      (measurableSet_winsFrom hmeas))]
  refine lintegral_congr fun y => congrArg (iidUniform r) <| by
    ext tail
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNth_zero']

private theorem iidUniform_winsFrom_le (stop : List ℝ → Bool) :
    ∀ (r : ℕ) (past : List ℝ), (∀ y ∈ past, y ∈ Set.Icc (0 : ℝ) 1) →
      MeasurableRuleFrom stop past r →
      iidUniform r {x : Fin r → ℝ | WinsFrom stop past x} ≤
        ENNReal.ofReal (gmValue r (past.foldl max 0))
  | 0, past, _, _ => by
      simp [show {x : Fin 0 → ℝ | WinsFrom stop past x} = ∅ from by ext x; simp [WinsFrom],
        gmValue]
  | r + 1, past, hpast, hmeas => by
      set m := past.foldl max 0
      obtain ⟨hmIcc, hm_iff⟩ := list_max_mem_Icc past hpast
      rw [iidUniform_succ_winsFrom hmeas]
      refine (lintegral_mono_ae ?_).trans_eq (lintegral_unitUniform_gmStep r hmIcc)
      rw [unitUniform]
      filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
      have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.le⟩
      cases hst : stop (y :: past)
      · rw [winsFrom_cons_of_stop_false hst]
        have hpast' : ∀ z ∈ y :: past, z ∈ Set.Icc (0 : ℝ) 1 := fun z hz =>
          (List.mem_cons.mp hz).elim (· ▸ hyIcc) (hpast z)
        refine (iidUniform_winsFrom_le stop r (y :: past) hpast'
          (measurableRuleFrom_cons hmeas y)).trans ?_
        rw [list_max_cons hpast hyIcc]
        split_ifs with hlt
        · rw [max_eq_left hlt.le]
        · rw [max_eq_right (not_lt.mp hlt)]
          exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      · by_cases hmy : m ≤ y
        · rw [winsFrom_cons_of_stop_true hst ((hm_iff y hy.1).mpr hmy), iidUniform_all_le r hyIcc]
          simp only [not_lt.mpr hmy, ↓reduceIte]
          exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
        · have hempty : {tail : Fin r → ℝ | WinsFrom stop past (Fin.cons y tail)} = ∅ := by
            ext tail
            simp only [Set.mem_ofPred_eq, WinsFrom, Set.mem_empty_iff_false, iff_false,
              not_exists, not_and]
            intro i hi hpast_le _
            simp only [List.ofFn_succ, Fin.cons_zero, stopIndex, hst, ↓reduceIte] at hi
            obtain rfl : i = 0 := Fin.ext (Option.some.inj hi).symm
            exact hmy ((hm_iff y hy.1).mp (by simpa using hpast_le))
          simp [hempty]

private theorem iidUniform_winsFrom_gmThresholdRule (n : ℕ) :
    ∀ (r : ℕ) (past : List ℝ), past.length + r = n →
      (∀ y ∈ past, y ∈ Set.Icc (0 : ℝ) 1) →
      iidUniform r {x : Fin r → ℝ | WinsFrom (gmThresholdRule n) past x} =
        ENNReal.ofReal (gmValue r (past.foldl max 0))
  | 0, past, _, _ => by
      simp [show {x : Fin 0 → ℝ | WinsFrom (gmThresholdRule n) past x} = ∅ from by
        ext x; simp [WinsFrom], gmValue]
  | r + 1, past, hlen, hpast => by
      set m := past.foldl max 0
      obtain ⟨hmIcc, hm_iff⟩ := list_max_mem_Icc past hpast
      rw [iidUniform_succ_winsFrom (measurableRuleFrom_of_measurableRule
        (measurableRule_gmThresholdRule n) past (r + 1) hlen)]
      refine (lintegral_congr_ae ?_).trans (lintegral_unitUniform_gmStep r hmIcc)
      rw [unitUniform]
      filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
      have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.le⟩
      have hrule_iff : gmThresholdRule n (y :: past) = true ↔ m ≤ y ∧ gmThreshold r ≤ y := by
        simp only [gmThresholdRule, decide_eq_true_eq, show past.length < n by omega, true_and,
          show n - 1 - past.length = r by omega, hm_iff y hy.1]; rfl
      have hpast' : ∀ z ∈ y :: past, z ∈ Set.Icc (0 : ℝ) 1 := fun z hz =>
        (List.mem_cons.mp hz).elim (· ▸ hyIcc) (hpast z)
      by_cases hstop : m ≤ y ∧ gmThreshold r ≤ y
      · rw [winsFrom_cons_of_stop_true (hrule_iff.mpr hstop) ((hm_iff y hy.1).mpr hstop.1),
          iidUniform_all_le r hyIcc, max_eq_left ((gmValue_le_pow_iff r hyIcc).mpr hstop.2)]
        simp only [not_lt.mpr hstop.1, ↓reduceIte]
      · have hst : gmThresholdRule n (y :: past) = false :=
          Bool.eq_false_iff.mpr fun ht => hstop (hrule_iff.mp ht)
        rw [winsFrom_cons_of_stop_false hst, iidUniform_winsFrom_gmThresholdRule n r (y :: past)
          (by simp; omega) hpast', list_max_cons hpast hyIcc]
        by_cases hlt : y < m
        · simp only [m, hlt, ↓reduceIte, max_eq_left hlt.le]
        · have hmy : m ≤ y := not_lt.mp hlt
          have hge_pow : y ^ r ≤ gmValue r y :=
            le_of_not_ge fun hle => hstop ⟨hmy, (gmValue_le_pow_iff r hyIcc).mp hle⟩
          simp only [m, hlt, ↓reduceIte, max_eq_right hmy, max_eq_right hge_pow]

/-- Every measurable stopping rule wins with probability at most `gmValue n 0`. -/
theorem winProb_le_gmValue {stop : List ℝ → Bool} {n : ℕ} (hmeas : MeasurableRule stop n) :
    winProb stop n ≤ gmValue n 0 := by
  have hle : iidUniform n {x | Wins stop x} ≤ ENNReal.ofReal (gmValue n 0) := by
    simpa [winsFrom_nil_iff] using
      iidUniform_winsFrom_le stop n [] (by simp) (measurableRuleFrom_nil hmeas)
  have hnn : 0 ≤ gmValue n 0 := gmValue_nonneg n ⟨le_rfl, zero_le_one⟩
  unfold winProb
  ennreal_to_real at hle
  exact hle

/-- **Exact win probability of the Gilbert–Mosteller threshold rule.** -/
theorem winProb_gmThresholdRule (n : ℕ) : winProb (gmThresholdRule n) n = gmValue n 0 := by
  have heq : iidUniform n {x | Wins (gmThresholdRule n) x} = ENNReal.ofReal (gmValue n 0) := by
    simpa [winsFrom_nil_iff] using iidUniform_winsFrom_gmThresholdRule n n [] (by simp) (by simp)
  have hnn : 0 ≤ gmValue n 0 := gmValue_nonneg n ⟨le_rfl, zero_le_one⟩
  unfold winProb
  ennreal_to_real at heq
  exact heq

/-- **Optimality of the Gilbert–Mosteller threshold rule** ([GilbertMosteller1966]): no measurable
stopping rule beats `gmThresholdRule n` on `n` i.i.d. `Uniform[0, 1)` draws. -/
theorem winProb_le_winProb_gmThresholdRule {stop : List ℝ → Bool} {n : ℕ}
    (hmeas : MeasurableRule stop n) :
    winProb stop n ≤ winProb (gmThresholdRule n) n := by
  rw [winProb_gmThresholdRule]
  exact winProb_le_gmValue hmeas

/-! ### Closed-form formula for `gmValue n 0` and exact small-`n` values -/

private noncomputable def gmPolyDeriv (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k,
    (1 / (j : ℝ)) * (((k - j : ℕ) : ℝ) * x ^ (k - j - 1) - (k : ℝ) * x ^ (k - 1))

private theorem hasDerivAt_gmPoly (k : ℕ) (x : ℝ) :
    HasDerivAt (gmPoly k) (gmPolyDeriv k x) x :=
  HasDerivAt.fun_sum fun j _ =>
    ((hasDerivAt_pow (k - j) x).sub (hasDerivAt_pow k x)).const_mul (1 / (j : ℝ))

private noncomputable def gmAnti (n k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k,
    (1 / (j : ℝ)) *
      (((k - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) * x ^ (n - j) - (k : ℝ) / (n : ℝ) * x ^ n)

private theorem hasDerivAt_gmAnti {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : ℝ) :
    HasDerivAt (gmAnti n k) (x ^ (n - k) * gmPolyDeriv k x) x := by
  unfold gmAnti gmPolyDeriv
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun j hj => ?_
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  have hn_ne : (n : ℝ) ≠ 0 := by cast_linarith
  have h1 : HasDerivAt (fun y : ℝ => ((k - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) * y ^ (n - j))
      (x ^ (n - k) * (((k - j : ℕ) : ℝ) * x ^ (k - j - 1))) x := by
    refine ((hasDerivAt_pow (n - j) x).const_mul _).congr_deriv ?_
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · simp
    · have hnj : ((n - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - j ≠ 0 by omega)
      rw [show n - j - 1 = (n - k) + (k - j - 1) by omega, pow_add]; field_simp [hnj]
  have h2 : HasDerivAt (fun y : ℝ => (k : ℝ) / (n : ℝ) * y ^ n)
      (x ^ (n - k) * ((k : ℝ) * x ^ (k - 1))) x := by
    refine ((hasDerivAt_pow n x).const_mul _).congr_deriv ?_
    rw [show n - 1 = (n - k) + (k - 1) by omega, pow_add]; field_simp [hn_ne]
  exact ((h1.sub h2).const_mul (1 / (j : ℝ))).congr_deriv (by ring)

private theorem hasDerivAt_gmValue_on_piece :
    ∀ (r k : ℕ), 1 ≤ k → k ≤ r →
      ∀ x ∈ Set.Ioo (gmThreshold (k - 1)) (if k < r then gmThreshold k else 1),
        HasDerivAt (gmValue r) (x ^ (r - k) * gmPolyDeriv k x) x
  | 0, _, hk1, hkr, _, _ => by omega
  | r + 1, k, hk1, hkr, x, hx => by
      rcases eq_or_lt_of_le hkr with rfl | hlt
      · simp only [lt_self_iff_false, ↓reduceIte, Nat.add_sub_cancel] at hx
        have heq : gmValue (r + 1) =ᶠ[𝓝 x] gmPoly (r + 1) := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
          exact gmValue_succ_eq_gmPoly r hy.1.le hy.2.le
        simpa using (hasDerivAt_gmPoly (r + 1) x).congr_of_eventuallyEq heq
      · have hkr' : k ≤ r := Nat.le_of_lt_succ hlt
        simp only [hlt, ↓reduceIte] at hx
        have hx_lt_tr : x < gmThreshold r :=
          hx.2.trans_le (gmThreshold_strictMono.monotone hkr')
        have hx_pos : 0 < x := (gmThreshold_nonneg (k - 1)).trans_lt hx.1
        have hx_lt1 : x < 1 := hx_lt_tr.trans (gmThreshold_lt_one r)
        have hih := hasDerivAt_gmValue_on_piece r k hk1 hkr' x
          ⟨hx.1, by split_ifs <;> [exact hx.2; exact hx_lt1]⟩
        have hmax_cont : ContinuousOn (fun y : ℝ => max (y ^ r) (gmValue r y)) (Set.Icc 0 1) :=
          (continuousOn_pow r).sup (gmValue_continuousOn r)
        have hd_int := intervalIntegral.integral_hasDerivAt_left
          ((hmax_cont.mono (Set.uIcc_subset_Icc ⟨hx_pos.le, hx_lt1.le⟩
            ⟨zero_le_one, le_rfl⟩)).intervalIntegrable)
          ((hmax_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x
            ⟨hx_pos, hx_lt1⟩)
          (hmax_cont.continuousAt (Icc_mem_nhds hx_pos hx_lt1))
        have hmax_eq : max (x ^ r) (gmValue r x) = gmValue r x :=
          max_eq_right (le_of_not_ge fun hle => not_le.mpr hx_lt_tr
            ((gmValue_le_pow_iff r ⟨hx_pos.le, hx_lt1.le⟩).mp hle))
        refine (((hasDerivAt_id' x).mul hih).add hd_int).congr_deriv ?_
        rw [hmax_eq, show r + 1 - k = (r - k) + 1 by omega, pow_succ]; ring

/-- **Exact closed-form formula for the optimal full-information win probability**:
`gmValue n 0 = 1 / n + (1 / n) * ∑_{k=1}^{n-1} ∑_{j=1}^k (gmThreshold k)^{n - j} / (n - j)`
for every `n ≥ 1`. -/
theorem gmValue_zero_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    gmValue n 0 =
      1 / (n : ℝ) +
        (1 / (n : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) := by
  let a : ℕ → ℝ := fun k => if k < n then gmThreshold k else 1
  have ha0 : a 0 = 0 := by simp [a, show 0 < n by omega, gmThreshold_zero]
  have han : a n = 1 := by simp [a]
  have ha_Icc (k : ℕ) : a k ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [a]; split_ifs
    · exact ⟨gmThreshold_nonneg k, (gmThreshold_lt_one k).le⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hpiece (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      gmValue n (a k) - gmValue n (a (k - 1)) = gmAnti n k (a k) - gmAnti n k (a (k - 1)) := by
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have ha_prev : a (k - 1) = gmThreshold (k - 1) := by simp [a, show k - 1 < n by omega]
    have hle : a (k - 1) ≤ a k := by
      rw [ha_prev]; simp only [a]; split_ifs
      · exact (gmThreshold_strictMono (by omega)).le
      · exact (gmThreshold_lt_one _).le
    have hint : IntervalIntegrable (fun x : ℝ => x ^ (n - k) * gmPolyDeriv k x)
        volume (a (k - 1)) (a k) :=
      (by unfold gmPolyDeriv; fun_prop : Continuous _).intervalIntegrable _ _
    have hV := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      ((gmValue_continuousOn n).mono fun x hx =>
        ⟨(ha_Icc (k - 1)).1.trans hx.1, hx.2.trans (ha_Icc k).2⟩)
      (fun x hx => hasDerivAt_gmValue_on_piece n k hk1 hkn x (by rwa [← ha_prev])) hint
    have hA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (fun x _ => (hasDerivAt_gmAnti hk1 hkn x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_gmAnti hk1 hkn x) hint
    linarith
  have htel : gmValue n 0 = -∑ k ∈ Finset.Icc 1 n, (gmAnti n k (a k) - gmAnti n k (a (k - 1))) := by
    have hsum : ∑ k ∈ Finset.Icc 1 n, (gmValue n (a k) - gmValue n (a (k - 1))) = -gmValue n 0 := by
      rw [sum_Icc_one_eq_sum_range]
      simpa [ha0, han, gmValue_one] using Finset.sum_range_sub (fun j => gmValue n (a j)) n
    rw [Finset.sum_congr rfl hpiece] at hsum; linarith
  have hrearrange :
      -∑ k ∈ Finset.Icc 1 n, (gmAnti n k (a k) - gmAnti n k (a (k - 1))) =
        gmAnti n 1 (a 0) - gmAnti n n (a n) +
          ∑ k ∈ Finset.Icc 1 (n - 1), (gmAnti n (k + 1) (a k) - gmAnti n k (a k)) := by
    rw [Finset.sum_sub_distrib, sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range,
      sum_Icc_one_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    have hL : ∑ i ∈ Finset.range n, gmAnti n (i + 1) (a (i + 1)) =
        (∑ i ∈ Finset.range (n - 1), gmAnti n (i + 1) (a (i + 1))) + gmAnti n n (a n) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ,
        show n - 1 + 1 = n by omega]
    have hR : ∑ i ∈ Finset.range n, gmAnti n (i + 1) (a i) =
        gmAnti n 1 (a 0) + ∑ i ∈ Finset.range (n - 1), gmAnti n (i + 2) (a (i + 1)) := by
      rw [← Nat.sub_add_cancel hn, Finset.sum_range_succ', add_comm, zero_add]
      simp only [Nat.sub_add_cancel hn]
    rw [hL, hR, Finset.sum_sub_distrib]; ring
  have hF0 : gmAnti n 1 (a 0) = 0 := by
    rw [ha0]; unfold gmAnti; simp [zero_pow (show n ≠ 0 by omega)]
  have hFn : -gmAnti n n (a n) = 1 / (n : ℝ) := by
    rw [han]; unfold gmAnti
    have hn_ne : (n : ℝ) ≠ 0 := by cast_linarith
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      show n - 1 + 1 = n by omega]
    rw [Finset.sum_eq_zero fun j hj => by
      have hnj : ((n - j : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (show n - j ≠ 0 by have := (Finset.mem_Icc.mp hj).2; omega)
      simp [div_self hnj, div_self hn_ne], zero_add]
    simp [div_self hn_ne]
  have hjump (k : ℕ) (hk : k ∈ Finset.Icc 1 (n - 1)) :
      gmAnti n (k + 1) (a k) - gmAnti n k (a k) =
        (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) := by
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    rw [show a k = gmThreshold k by simp [a, show k < n by omega]]
    set t := gmThreshold k
    have hn_ne : (n : ℝ) ≠ 0 := by cast_linarith
    unfold gmAnti
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), add_sub_right_comm, ← Finset.sum_sub_distrib]
    have hlast : (1 / ((k + 1 : ℕ) : ℝ)) *
        (((k + 1 - (k + 1) : ℕ) : ℝ) / ((n - (k + 1) : ℕ) : ℝ) * t ^ (n - (k + 1)) -
          ((k + 1 : ℕ) : ℝ) / (n : ℝ) * t ^ n) = -(t ^ n / (n : ℝ)) := by
      simp only [Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, zero_sub]
      field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity, hn_ne]
    have htk_eq : t ^ n / (n : ℝ) =
        ∑ j ∈ Finset.Icc 1 k,
          (t ^ (n - j) / ((j : ℝ) * (n : ℝ)) - t ^ n / ((j : ℝ) * (n : ℝ))) := by
      have hmul : t ^ n / (n : ℝ) = (t ^ (n - k) / (n : ℝ)) * gmPoly k t := by
        rw [gmPoly_eq_pow_mul_gmSum k (gmThreshold_pos hk1).ne', gmSum_gmThreshold hk1, mul_one,
          div_mul_eq_mul_div, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hmul, gmPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk := (Finset.mem_Icc.mp hj).2
      have h1 : t ^ (n - k) * t ^ (k - j) = t ^ (n - j) := by rw [← pow_add]; congr 1; omega
      have h2 : t ^ (n - k) * t ^ k = t ^ n := by rw [← pow_add]; congr 1; omega
      calc (t ^ (n - k) / (n : ℝ)) * ((1 / (j : ℝ)) * (t ^ (k - j) - t ^ k))
          = (t ^ (n - k) * t ^ (k - j) - t ^ (n - k) * t ^ k) / ((j : ℝ) * (n : ℝ)) := by ring
        _ = _ := by rw [h1, h2]; ring
    rw [hlast, htk_eq, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have hj_ne : (j : ℝ) ≠ 0 := by cast_linarith
    have hjn : j < n := by omega
    have hnj_ne : (n : ℝ) - (j : ℝ) ≠ 0 := by cast_linarith
    rw [show k + 1 - j = (k - j) + 1 by omega, Nat.cast_sub hjn.le]
    push_cast; field_simp [hj_ne, hnj_ne, hn_ne]; ring
  rw [htel, hrearrange, hF0, zero_sub, hFn, Finset.sum_congr rfl hjump, ← Finset.mul_sum]

/-- Exact value for `n = 1`: `winProb (gmThresholdRule 1) 1 = 1`. -/
theorem gmValue_one_zero : gmValue 1 0 = 1 := by
  rw [gmValue_zero_eq_sum (le_refl 1)]
  simp

/-- Exact value for `n = 2`: `winProb (gmThresholdRule 2) 2 = 3 / 4`. -/
theorem gmValue_two_zero : gmValue 2 0 = 3 / 4 := by
  rw [gmValue_zero_eq_sum (by omega)]
  simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one, div_one,
    gmThreshold_one]
  norm_num

/-- Exact value for `n = 3`: `winProb (gmThresholdRule 3) 3 = (293 + 48 * √6) / 600`. -/
theorem gmValue_three_zero : gmValue 3 0 = (293 + 48 * Real.sqrt 6) / 600 := by
  rw [gmValue_zero_eq_sum (by omega)]
  have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc11 : Finset.Icc 1 1 = {1} := by decide
  rw [show (3 - 1 : ℕ) = 2 by rfl, hIcc12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    hIcc11, Finset.sum_singleton, hIcc12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [gmThreshold_one, gmThreshold_two]
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  norm_num
  nlinarith [hsq6]

/-! ### Monotonicity via minimum-deletion coupling -/

private theorem volume_restrict_Ico_eq_map {m : ℝ} (hm : m < 1) :
    volume.restrict (Set.Ico m 1) =
      ENNReal.ofReal (1 - m) • Measure.map (fun t : ℝ => m + (1 - m) * t) unitUniform := by
  have hpos : 0 < 1 - m := sub_pos.mpr hm
  have haff : Measurable (fun t : ℝ => m + (1 - m) * t) := by fun_prop
  ext s hs
  rw [Measure.restrict_apply hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply haff hs, unitUniform, Measure.restrict_apply (haff hs)]
  have hpre : ((fun t : ℝ => m + (1 - m) * t) ⁻¹' s) ∩ Set.Ico 0 1 =
      ((1 - m) * ·) ⁻¹' ((m + ·) ⁻¹' (s ∩ Set.Ico m 1)) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    exact ⟨fun ⟨ht, h0, h1⟩ => ⟨ht, by nlinarith, by nlinarith⟩,
      fun ⟨ht, h0, h1⟩ => ⟨ht, by nlinarith, by nlinarith⟩⟩
  rw [hpre, Real.volume_preimage_mul_left hpos.ne', measure_preimage_add,
    abs_of_pos (inv_pos.mpr hpos), ENNReal.ofReal_inv_of_pos hpos, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]

private theorem pi_restrict_Ico_eq_map (n : ℕ) {m : ℝ} (hm : m < 1) (S : Set (Fin n → ℝ))
    (hS : MeasurableSet S) :
    Measure.pi (fun _ : Fin n => volume.restrict (Set.Ico m 1)) S =
      ENNReal.ofReal (1 - m) ^ n *
        iidUniform n ((fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) ⁻¹' S) := by
  have haff1 : Measurable (fun t : ℝ => m + (1 - m) * t) := by fun_prop
  have hmeas_aff : Measurable (fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) :=
    measurable_pi_iff.mpr fun j => haff1.comp (measurable_pi_apply j)
  have hpi : Measure.pi (fun _ : Fin n => volume.restrict (Set.Ico m 1)) =
      ENNReal.ofReal (1 - m) ^ n •
        Measure.map (fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) (iidUniform n) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply hmeas_aff (MeasurableSet.univ_pi hs),
      show (fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun j : Fin n => (fun t : ℝ => m + (1 - m) * t) ⁻¹' (s j) from by ext y; simp,
      iidUniform, Measure.pi_pi]
    have h1 (j : Fin n) : volume.restrict (Set.Ico m 1) (s j) =
        ENNReal.ofReal (1 - m) * unitUniform ((fun t : ℝ => m + (1 - m) * t) ⁻¹' (s j)) := by
      rw [volume_restrict_Ico_eq_map hm, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.map_apply haff1 (hs j)]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpi, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.map_apply hmeas_aff hS]

private theorem list_ofFn_insertNth {α : Type*} :
    ∀ {n : ℕ} (k : Fin (n + 1)) (m : α) (z : Fin n → α),
      List.ofFn (Fin.insertNth k m z) =
        (List.ofFn z).take k.val ++ m :: (List.ofFn z).drop k.val
  | 0, k, m, z => by fin_cases k; simp [List.ofFn_succ]
  | n + 1, k, m, z => by
      refine Fin.cases ?_ (fun k => ?_) k
      · simp [List.ofFn_succ]
      · conv_lhs => rw [← Fin.cons_self_tail z, Fin.insertNth_succ_cons]
        rw [List.ofFn_succ (f := Fin.cons _ _), List.ofFn_succ (f := z), Fin.cons_zero,
          Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        simp only [Fin.cons_succ]
        exact congrArg (z 0 :: ·) (list_ofFn_insertNth k m (Fin.tail z))

private theorem list_reverse_map_split {α β : Type*} (l : List α) (f : α → β) {k : ℕ} :
    (l.reverse.map f).drop (l.length - k) = ((l.map f).take k).reverse ∧
    (l.reverse.map f).take (l.length - k) = ((l.map f).drop k).reverse := by
  have hrev : l.reverse.map f = ((l.map f).drop k).reverse ++ ((l.map f).take k).reverse := by
    rw [List.map_reverse, ← List.reverse_append, List.take_append_drop]
  have hlen : ((l.map f).drop k).reverse.length = l.length - k := by simp
  rw [hrev, ← hlen]
  exact ⟨List.drop_left, List.take_left⟩

/-- Deterministic `n`-item rule obtained by injecting a fixed value `m` at position `k : Fin (n+1)`
and rescaling all observed values via `u ↦ m + (1 - m) * u`. -/
private def injectRule {n : ℕ} (stop : List ℝ → Bool) (k : Fin (n + 1)) (m : ℝ) : List ℝ → Bool :=
  fun h =>
    let h' := h.map fun u => m + (1 - m) * u
    if h.length ≤ k.val then
      stop h'
    else
      let d := h.length - k.val
      !(stop (m :: h'.drop d)) && stop (h'.take d ++ m :: h'.drop d)

private theorem measurableRule_injectRule {n : ℕ} {stop : List ℝ → Bool}
    (hmeas : MeasurableRule stop (n + 1)) (k : Fin (n + 1)) (m : ℝ) :
    MeasurableRule (injectRule stop k m) n := by
  intro j
  let f : ℝ → ℝ := fun t => m + (1 - m) * t
  have hf : Measurable f := by fun_prop
  have hfv : Measurable fun (v : Fin (j.val + 1) → ℝ) (i : Fin (j.val + 1)) => f (v i) :=
    measurable_pi_iff.mpr fun i => hf.comp (measurable_pi_apply i)
  by_cases hjk : j.val + 1 ≤ k.val
  · have hrew : (fun v : Fin (j.val + 1) → ℝ => injectRule stop k m (List.ofFn v).reverse) =
        (fun u : Fin (j.val + 1) → ℝ => stop (List.ofFn u).reverse) ∘ (fun v i => f (v i)) := by
      funext v
      simp only [injectRule, Function.comp_apply, List.length_reverse, List.length_ofFn, hjk,
        ↓reduceIte, List.map_reverse, List.map_ofFn]; rfl
    rw [hrew]
    exact (hmeas ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).comp hfv
  · push Not at hjk
    have hsplit (v : Fin (j.val + 1) → ℝ) := list_reverse_map_split (List.ofFn v) f (k := k.val)
    let g1 : (Fin (j.val + 1) → ℝ) → (Fin (k.val + 1) → ℝ) := fun v =>
      Fin.snoc (fun i : Fin k.val => f (v ⟨i.val, by omega⟩)) m
    let k' : Fin (j.val + 2) := ⟨k.val, by omega⟩
    let g2 : (Fin (j.val + 1) → ℝ) → (Fin (j.val + 2) → ℝ) := fun v =>
      Fin.insertNth k' m (fun i => f (v i))
    have hg1 : Measurable g1 :=
      measurable_pi_iff.mpr fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa only [g1, Fin.snoc_last] using measurable_const
        · have heq : (fun v : Fin (j.val + 1) → ℝ => g1 v i.castSucc) =
              f ∘ fun v => v ⟨i.val, by omega⟩ := by
            funext v; simp [g1, Fin.snoc_castSucc]
          rw [heq]; exact hf.comp (measurable_pi_apply _)
    have hg2 : Measurable g2 :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j.val + 2) => ℝ) k').symm.measurable.comp
        (measurable_const.prodMk hfv)
    have hrew : (fun v : Fin (j.val + 1) → ℝ => injectRule stop k m (List.ofFn v).reverse) =
        (fun p : Bool × Bool => !p.1 && p.2) ∘ fun v =>
          (stop (List.ofFn (g1 v)).reverse, stop (List.ofFn (g2 v)).reverse) := by
      funext v
      obtain ⟨hdrop, htake⟩ := hsplit v
      simp only [List.length_ofFn, List.map_ofFn] at hdrop htake
      have h1 : m :: ((List.ofFn v).reverse.map f).drop (j.val + 1 - k.val) =
          (List.ofFn (g1 v)).reverse := by
        rw [hdrop, ← List.reverse_concat, list_take_ofFn (show k.val ≤ j.val + 1 by omega),
          List.ofFn_succ']
        simp [g1, Fin.snoc_last, Fin.snoc_castSucc]
      have h2 : ((List.ofFn v).reverse.map f).take (j.val + 1 - k.val) ++
            m :: ((List.ofFn v).reverse.map f).drop (j.val + 1 - k.val) =
          (List.ofFn (g2 v)).reverse := by
        rw [htake, hdrop]
        simp only [g2, list_ofFn_insertNth, List.reverse_append, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        rfl
      simp only [Function.comp_apply, injectRule, List.length_reverse, List.length_ofFn,
        not_le.mpr hjk, ↓reduceIte]
      change (!(stop (m :: ((List.ofFn v).reverse.map f).drop (j.val + 1 - k.val))) &&
          stop (((List.ofFn v).reverse.map f).take (j.val + 1 - k.val) ++
            m :: ((List.ofFn v).reverse.map f).drop (j.val + 1 - k.val))) = _
      rw [h2, h1]
    rw [hrew]
    exact (Measurable.of_discrete (f := fun p : Bool × Bool => !p.1 && p.2)).comp
      (((hmeas k).comp hg1).prodMk ((hmeas ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).comp hg2))

private theorem wins_injectRule_of_wins {n : ℕ} (hn : 1 ≤ n) (stop : List ℝ → Bool)
    (k : Fin (n + 1)) {m : ℝ} (hm : m < 1) {y : Fin n → ℝ} (hy_pos : ∀ j : Fin n, 0 < y j)
    (hw : Wins stop (Fin.insertNth k m fun j => m + (1 - m) * y j)) :
    Wins (injectRule stop k m) y := by
  let f : ℝ → ℝ := fun u => m + (1 - m) * u
  set z : Fin n → ℝ := fun j => f (y j)
  set x : Fin (n + 1) → ℝ := Fin.insertNth k m z
  obtain ⟨p, hstop_p, hmax_p⟩ := hw
  have hp_ne : p ≠ k := fun hpk => by
    have hle := hpk ▸ hmax_p (k.succAbove ⟨0, hn⟩)
    simp only [x, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, z, f] at hle
    nlinarith [hy_pos ⟨0, hn⟩]
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hp_ne
  have hsi := (stopIndex_eq_some_iff stop (k.succAbove i).val [] (List.ofFn x)
    (by simp [(k.succAbove i).isLt])).mp hstop_p
  simp only [List.append_nil] at hsi
  have hx_list : List.ofFn x = (List.ofFn z).take k.val ++ m :: (List.ofFn z).drop k.val :=
    list_ofFn_insertNth k m z
  have hlen_tk : ((List.ofFn z).take k.val).length = k.val := by
    simp only [List.length_take, List.length_ofFn, min_eq_left (Nat.le_of_lt_succ k.isLt)]
  have hval_eval (j : ℕ) (hjn : j < n) (hj_le : j ≤ i.val) :
      injectRule stop k m ((List.ofFn y).take (j + 1)).reverse =
        stop ((List.ofFn x).take ((k.succAbove ⟨j, hjn⟩).val + 1)).reverse := by
    have hlen : (((List.ofFn y).take (j + 1)).reverse).length = j + 1 := by simp; omega
    have hmap_take : ((List.ofFn y).take (j + 1)).map f = (List.ofFn z).take (j + 1) := by
      rw [List.map_take, List.map_ofFn]; rfl
    simp only [injectRule, hlen]
    by_cases hjk : j < k.val
    · have hsucc_val : (k.succAbove ⟨j, hjn⟩).val = j := by
        simp [Fin.succAbove, Fin.lt_def, hjk]
      simp only [show j + 1 ≤ k.val by omega, ↓reduceIte, hsucc_val]
      rw [show (((List.ofFn y).take (j + 1)).reverse.map f) =
            ((List.ofFn x).take (j + 1)).reverse by
        rw [List.map_reverse, hmap_take, hx_list, List.take_append_of_le_length (by omega),
          List.take_take, min_eq_left (by omega)]]
    · push Not at hjk
      have hsucc_val : (k.succAbove ⟨j, hjn⟩).val = j + 1 := by
        simp [Fin.succAbove, Fin.lt_def, not_lt.mpr hjk]
      have hk_lt_p : k.val < (k.succAbove i).val := by
        have hv : (k.succAbove i).val = i.val + 1 := by
          simp [Fin.succAbove, Fin.lt_def, show ¬ (i.val < k.val) by omega]
        omega
      obtain ⟨hdrop, htake⟩ := list_reverse_map_split ((List.ofFn y).take (j + 1)) f (k := k.val)
      simp only [List.length_take, List.length_ofFn, min_eq_left (Nat.succ_le_of_lt hjn),
        hmap_take, List.take_take, min_eq_left (show k.val ≤ j + 1 by omega)] at hdrop htake
      have hhist_k : m :: (((List.ofFn y).take (j + 1)).reverse.map f).drop (j + 1 - k.val) =
          ((List.ofFn x).take (k.val + 1)).reverse := by
        rw [hdrop, hx_list, List.take_append, hlen_tk, Nat.add_sub_cancel_left,
          List.take_take, min_eq_right (Nat.le_succ k.val), List.take_succ_cons, List.take_zero,
          List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append]
      have hhist_ge :
          (((List.ofFn y).take (j + 1)).reverse.map f).take (j + 1 - k.val) ++
            m :: (((List.ofFn y).take (j + 1)).reverse.map f).drop (j + 1 - k.val) =
          ((List.ofFn x).take (j + 2)).reverse := by
        rw [htake, hdrop, hx_list, List.take_append, hlen_tk,
          List.take_take, min_eq_right (show k.val ≤ j + 2 by omega),
          show j + 2 - k.val = (j + 1 - k.val) + 1 by omega, List.take_succ_cons,
          List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
          List.drop_take]
      simp only [show ¬ (j + 1 ≤ k.val) by omega, ↓reduceIte, hsucc_val]
      change (!(stop (m :: (((List.ofFn y).take (j + 1)).reverse.map f).drop (j + 1 - k.val))) &&
          stop ((((List.ofFn y).take (j + 1)).reverse.map f).take (j + 1 - k.val) ++
            m :: (((List.ofFn y).take (j + 1)).reverse.map f).drop (j + 1 - k.val))) = _
      rw [hhist_ge, hhist_k, hsi.1 k.val hk_lt_p]; rfl
  refine ⟨i, ?_, fun j => ?_⟩
  · rw [stopIndex_eq_some_iff (injectRule stop k m) i.val [] (List.ofFn y) (by simp)]
    simp only [List.append_nil]
    exact ⟨fun j hj => by
        rw [hval_eval j (lt_trans hj i.isLt) hj.le]
        exact hsi.1 _ (Fin.strictMono_succAbove k hj),
      by rw [hval_eval i.val i.isLt le_rfl]; exact hsi.2⟩
  · have hle := hmax_p (k.succAbove j)
    simp only [x, Fin.insertNth_apply_succAbove, z, f] at hle
    nlinarith

/-- **Monotonicity of optimal full-information win probability** via minimum-deletion coupling:
for every `n ≥ 1`, `gmValue (n + 1) 0 ≤ gmValue n 0`. -/
theorem gmValue_zero_succ_le {n : ℕ} (hn : 1 ≤ n) : gmValue (n + 1) 0 ≤ gmValue n 0 := by
  rw [← winProb_gmThresholdRule (n + 1)]
  set stop := gmThresholdRule (n + 1)
  have hmeas : MeasurableRule stop (n + 1) := measurableRule_gmThresholdRule (n + 1)
  set W : Set (Fin (n + 1) → ℝ) := {x | Wins stop x}
  -- Almost every draw lies in (0, 1)^m and has no pairwise ties.
  have hIoo (m : ℕ) : ∀ᵐ x ∂iidUniform m, ∀ j : Fin m, x j ∈ Set.Ioo (0 : ℝ) 1 := by
    have hcompl : iidUniform m (Set.univ.pi fun _ : Fin m => Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => measurableSet_Ioo),
        iidUniform, Measure.pi_pi]
      simp [unitUniform, Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr Set.Ioo_subset_Ico_self, Real.volume_Ioo]
    exact ae_iff.mpr (by simpa only [Set.compl_def, Set.mem_univ_pi] using hcompl)
  have htie_zero (i j : Fin (n + 1)) (hij : i ≠ j) :
      iidUniform (n + 1) {x : Fin (n + 1) → ℝ | x i = x j} = 0 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    rw [iidUniform_succ_eq_prod i, Measure.prod_apply_symm (e.symm.measurable
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)))]
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
    refine (lintegral_congr (g := fun _ => 0) fun y => ?_).trans (by simp)
    have hpre : (fun t => (t, y)) ⁻¹' (e.symm ⁻¹' {x | x i = x (i.succAbove j')}) = {y j'} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, e,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [hpre, unitUniform, Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  -- Cover [0, 1)^{n+1} (a.e.) by the (n + 1) regions where coordinate k is the strict minimum.
  let E : Fin (n + 1) → Set (Fin (n + 1) → ℝ) := fun k =>
    {x | (∀ j, x j ∈ Set.Ico (0 : ℝ) 1) ∧ ∀ j, j ≠ k → x k < x j}
  have hcover : iidUniform (n + 1) W ≤ ∑ k : Fin (n + 1), iidUniform (n + 1) (W ∩ E k) := by
    have hties : ∀ᵐ x ∂iidUniform (n + 1), ∀ i j : Fin (n + 1), i ≠ j → x i ≠ x j := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro hij
      exact ae_iff.mpr (by simpa only [not_not] using htie_zero i j hij)
    have hae_sub : (W : Set _) ≤ᵐ[iidUniform (n + 1)] (⋃ k : Fin (n + 1), W ∩ E k : Set _) := by
      filter_upwards [hIoo (n + 1), hties] with x hx_oo hx_ne hxW
      obtain ⟨k, -, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
      exact Set.mem_iUnion.mpr ⟨k, hxW, fun j => Set.Ioo_subset_Ico_self (hx_oo j),
        fun j hjk => lt_of_le_of_ne (hmin j (Finset.mem_univ j)) (hx_ne k j hjk.symm)⟩
    exact (measure_mono_ae hae_sub).trans (measure_iUnion_fintype_le _ _)
  have hWm : MeasurableSet W := by
    simpa [W, winsFrom_nil_iff] using measurableSet_winsFrom (measurableRuleFrom_nil hmeas)
  have hpiece (k : Fin (n + 1)) :
      iidUniform (n + 1) (W ∩ E k) ≤
        ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) * ENNReal.ofReal (gmValue n 0) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
    have hEm : MeasurableSet (E k) := by
      rw [show E k = (⋂ j : Fin (n + 1), (fun x : Fin (n + 1) → ℝ => x j) ⁻¹' Set.Ico 0 1) ∩
          ⋂ j : {j : Fin (n + 1) // j ≠ k}, {x : Fin (n + 1) → ℝ | x k < x j.val} from by
        ext x; simp [E, Subtype.forall]]
      exact (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ico).inter
        (MeasurableSet.iInter fun j =>
          measurableSet_lt (measurable_pi_apply k) (measurable_pi_apply j.val))
    rw [iidUniform_succ_eq_prod k, Measure.prod_apply (e.symm.measurable (hWm.inter hEm))]
    have hslice : (fun m : ℝ => iidUniform n (Prod.mk m ⁻¹' (e.symm ⁻¹' (W ∩ E k))))
        ≤ᵐ[unitUniform] fun m => ENNReal.ofReal (1 - m) ^ n * ENNReal.ofReal (gmValue n 0) := by
      rw [unitUniform]
      filter_upwards [ae_restrict_mem measurableSet_Ico] with m hm
      have hpre_sub : Prod.mk m ⁻¹' (e.symm ⁻¹' (W ∩ E k)) ⊆
          {z : Fin n → ℝ | Wins stop (Fin.insertNth k m z)} ∩
            Set.univ.pi fun _ : Fin n => Set.Ico m 1 := fun z ⟨hzW, hzE⟩ =>
        ⟨by simpa [e, W] using hzW, fun j _ =>
          ⟨by simpa [e] using (hzE.2 (k.succAbove j) (Fin.succAbove_ne k j)).le,
            by simpa [e] using (hzE.1 (k.succAbove j)).2⟩⟩
      have hS_meas : MeasurableSet {z : Fin n → ℝ | Wins stop (Fin.insertNth k m z)} :=
        (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hWm
      have hpi_eq : Measure.pi (fun _ : Fin n => volume.restrict (Set.Ico m 1)) =
          (iidUniform n).restrict (Set.univ.pi fun _ : Fin n => Set.Ico m 1) := by
        refine Measure.pi_eq fun s hs => ?_
        rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib,
          iidUniform, Measure.pi_pi]
        refine Finset.prod_congr rfl fun j _ => by
          rw [unitUniform, Measure.restrict_apply ((hs j).inter measurableSet_Ico),
            Measure.restrict_apply (hs j), Set.inter_assoc,
            Set.inter_eq_left.mpr (Set.Ico_subset_Ico_left hm.1)]
      refine (measure_mono hpre_sub).trans ?_
      rw [← Measure.restrict_apply hS_meas, ← hpi_eq, pi_restrict_Ico_eq_map n hm.2 _ hS_meas]
      gcongr
      have hae_inj : ((fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) ⁻¹'
            {z : Fin n → ℝ | Wins stop (Fin.insertNth k m z)}) ≤ᵐ[iidUniform n]
          ({y : Fin n → ℝ | Wins (injectRule stop k m) y} : Set _) := by
        filter_upwards [hIoo n] with y hy hyw
        exact wins_injectRule_of_wins hn stop k hm.2 (fun j => (hy j).1) hyw
      refine (measure_mono_ae hae_inj).trans ?_
      simpa [winsFrom_nil_iff] using iidUniform_winsFrom_le (injectRule stop k m) n [] (by simp)
        (measurableRuleFrom_nil (measurableRule_injectRule hmeas k m))
    refine (lintegral_mono_ae hslice).trans_eq ?_
    rw [lintegral_mul_const _ (by measurability)]
    congr 1
    rw [unitUniform, setLIntegral_congr Ioo_ae_eq_Ico.symm,
      setLIntegral_congr_fun (g := fun m => ENNReal.ofReal ((1 - m) ^ n)) measurableSet_Ioo
        fun m hm => (ENNReal.ofReal_pow (by linarith [hm.2]) n).symm,
      ← ofReal_intervalIntegral_eq_lintegral zero_le_one
        ((by fun_prop : Continuous fun m : ℝ => (1 - m) ^ n).intervalIntegrable 0 1)
        (fun y hy => pow_nonneg (by linarith [hy.2]) n),
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ n) 1]
    norm_num only
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]; push_cast; rfl
  have htotal : iidUniform (n + 1) W ≤ ENNReal.ofReal (gmValue n 0) :=
    (hcover.trans (Finset.sum_le_sum fun k _ => hpiece k)).trans_eq <| by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (n + 1)),
        mul_one_div_cancel (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), ENNReal.ofReal_one, one_mul]
  have hnn : 0 ≤ gmValue n 0 := gmValue_nonneg n ⟨le_rfl, zero_le_one⟩
  unfold winProb; ennreal_to_real at htotal; exact htotal

/-- The optimal win probability `gmValue n 0` is antitone on `n ≥ 1`. -/
theorem gmValue_zero_antitoneOn : AntitoneOn (fun n : ℕ => gmValue n 0) (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  induction hab with
  | refl => exact le_rfl
  | @step m hle ih =>
      exact (gmValue_zero_succ_le (le_trans ha1 hle)).trans (ih (le_trans ha1 hle))

/-! ### Asymptotic constant `gmC`, limit `gilbertMostellerConst`, and numeric bounds -/

private theorem integral_exp_mul {k : ℝ} (hk : k ≠ 0) (a b : ℝ) :
    ∫ w in a..b, Real.exp (k * w) = (Real.exp (k * b) - Real.exp (k * a)) / k := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp hk, integral_exp, smul_eq_mul,
    inv_mul_eq_div]

private theorem integral_zero_one_const_mul_pow (a : ℝ) (k : ℕ) :
    ∫ t in (0 : ℝ)..1, a * t ^ k = a / ((k + 1 : ℕ) : ℝ) := by
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero k), sub_zero, mul_div_assoc', mul_one, Nat.cast_add, Nat.cast_one]

private theorem integral_zero_one_poly_sum (N : ℕ) (a : ℕ → ℝ) :
    ∫ t in (0 : ℝ)..1, ∑ m ∈ Finset.range N, a m * t ^ m =
      ∑ m ∈ Finset.range N, a m / ((m + 1 : ℕ) : ℝ) := by
  rw [intervalIntegral.integral_finsetSum fun m _ =>
    (by fun_prop : Continuous fun t : ℝ => a m * t ^ m).intervalIntegrable 0 1]
  exact Finset.sum_congr rfl fun m _ => integral_zero_one_const_mul_pow (a m) m

/-- The singularity-free integrand `∫_{u=0}^1 c · e^{c x u} du`, which equals `(e^{c x} - 1) / x`
for `x ≠ 0` and `c` at `x = 0`. -/
private noncomputable def gmIntegrand (c x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, c * Real.exp (c * x * u)

private theorem gmIntegrand_eq_div {c x : ℝ} (hx : x ≠ 0) :
    gmIntegrand c x = (Real.exp (c * x) - 1) / x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [gmIntegrand]
  · unfold gmIntegrand
    rw [intervalIntegral.integral_const_mul, integral_exp_mul (mul_ne_zero hc hx),
      mul_one, mul_zero, Real.exp_zero]
    field_simp [hc, hx]

private theorem gmIntegrand_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : 0 ≤ gmIntegrand c x :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => mul_nonneg hc (Real.exp_pos _).le

private theorem gmIntegrand_strictMono_x {c : ℝ} (hc : 0 < c) : StrictMono (gmIntegrand c) := by
  intro x₁ x₂ hx
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    (fun u hu => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.le hc.le) hu.1.le)) hc.le)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hc⟩

private theorem gmIntegrand_continuous (c : ℝ) : Continuous (gmIntegrand c) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by unfold Function.uncurry; fun_prop) 0 1

/-- The Gilbert–Mosteller equation function `G(c) = ∫_0^1 (e^{c x} - 1) / x dx`. -/
@[expose] noncomputable def gmSeries (c : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, c * Real.exp (c * x * u)

private theorem gmSeries_eq (c : ℝ) : gmSeries c = ∫ x in (0 : ℝ)..1, gmIntegrand c x := rfl

private theorem gmSeries_strictMono : StrictMonoOn gmSeries (Set.Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  rw [gmSeries_eq, gmSeries_eq]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (gmIntegrand_continuous c₁).continuousOn (gmIntegrand_continuous c₂).continuousOn
    (fun x hx => intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun u : ℝ => c₁ * Real.exp (c₁ * x * u)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun u : ℝ => c₂ * Real.exp (c₂ * x * u)).intervalIntegrable 0 1)
      fun u hu => mul_le_mul hlt.le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlt.le hx.1.le) hu.1))
        (Real.exp_pos _).le hc₂)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        (by fun_prop : Continuous fun u : ℝ => c₁ * Real.exp (c₁ * (1 / 2) * u)).continuousOn
        (by fun_prop : Continuous fun u : ℝ => c₂ * Real.exp (c₂ * (1 / 2) * u)).continuousOn
        (fun u hu => mul_le_mul hlt.le (Real.exp_le_exp.mpr (by nlinarith [hu.1]))
          (Real.exp_pos _).le hc₂)
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
          mul_lt_mul' hlt.le (Real.exp_lt_exp.mpr (by nlinarith)) (Real.exp_pos _).le
            (lt_of_le_of_lt hc₁ hlt)⟩⟩

private theorem gmSeries_continuous : Continuous gmSeries := by
  change Continuous (fun c => ∫ x in (0 : ℝ)..1, gmIntegrand c x)
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry; fun_prop

private theorem gmSeries_bounds {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ Finset.range N, c ^ (m + 1) / (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ))) ≤
      gmSeries c ∧
    gmSeries c ≤
      (∑ m ∈ Finset.range N, c ^ (m + 1) / (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ))) +
        c ^ (N + 1) * ((N + 1 : ℕ) : ℝ) /
          (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ) ^ 2) := by
  rw [gmSeries_eq]
  have hterm (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      (∑ m ∈ Finset.range N, c ^ (m + 1) / ((m + 1).factorial : ℝ) * x ^ m) ≤ gmIntegrand c x ∧
      gmIntegrand c x ≤
        (∑ m ∈ Finset.range N, c ^ (m + 1) / ((m + 1).factorial : ℝ) * x ^ m) +
          (c ^ (N + 1) * ((N + 1 : ℕ) : ℝ) /
            (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ))) * x ^ N := by
    let a : ℕ → ℝ := fun m => c ^ (m + 1) * x ^ m / (m.factorial : ℝ)
    let E : ℝ := c ^ (N + 1) * x ^ N * ((N + 1 : ℕ) : ℝ) / ((N.factorial : ℝ) * (N : ℝ))
    have hpoly_eq (u : ℝ) : ∑ m ∈ Finset.range N, a m * u ^ m =
        c * ∑ m ∈ Finset.range N, (c * x * u) ^ m / (m.factorial : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      simp only [a, mul_pow, pow_succ]; ring
    have hE_eq (u : ℝ) : E * u ^ N =
        c * ((c * x * u) ^ N * ((N + 1 : ℕ) : ℝ) / ((N.factorial : ℝ) * (N : ℝ))) := by
      simp only [E, mul_pow, pow_succ]; ring
    have hint_poly : IntervalIntegrable (fun u : ℝ => ∑ m ∈ Finset.range N, a m * u ^ m)
        volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hint_exp : IntervalIntegrable (fun u : ℝ => c * Real.exp (c * x * u)) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hint_err : IntervalIntegrable (fun u : ℝ => E * u ^ N) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hsum_int : ∫ u in (0 : ℝ)..1, ∑ m ∈ Finset.range N, a m * u ^ m =
        ∑ m ∈ Finset.range N, c ^ (m + 1) / ((m + 1).factorial : ℝ) * x ^ m := by
      rw [integral_zero_one_poly_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [a, Nat.factorial_succ, div_div]; push_cast; ring
    have herr_int : ∫ u in (0 : ℝ)..1, E * u ^ N =
        (c ^ (N + 1) * ((N + 1 : ℕ) : ℝ) /
          (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ))) * x ^ N := by
      rw [integral_zero_one_const_mul_pow]; simp only [E]; ring
    refine ⟨?_, ?_⟩
    · rw [← hsum_int]
      refine intervalIntegral.integral_mono_on zero_le_one hint_poly hint_exp fun u hu => ?_
      rw [hpoly_eq u]
      exact mul_le_mul_of_nonneg_left
        (Real.sum_le_exp_of_nonneg (mul_nonneg (mul_nonneg hc0 hx.1) hu.1) N) hc0
    · have hle := intervalIntegral.integral_mono_on zero_le_one hint_exp (hint_poly.add hint_err)
        fun u hu => by
          rw [hpoly_eq u, hE_eq u, ← mul_add]
          have hcxu0 : 0 ≤ c * x * u := mul_nonneg (mul_nonneg hc0 hx.1) hu.1
          have hcx1 : c * x ≤ 1 := by nlinarith [hx.1, hx.2]
          have hcxu1 : c * x * u ≤ 1 := by nlinarith [hu.1, hu.2, mul_nonneg hc0 hx.1]
          have hb := Real.exp_bound' hcxu0 hcxu1 hN
          push_cast at hb ⊢
          exact mul_le_mul_of_nonneg_left hb hc0
      rwa [intervalIntegral.integral_add hint_poly hint_err, hsum_int, herr_int] at hle
  let b : ℕ → ℝ := fun m => c ^ (m + 1) / ((m + 1).factorial : ℝ)
  let F : ℝ := c ^ (N + 1) * ((N + 1 : ℕ) : ℝ) /
    (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ))
  have hint_lo : IntervalIntegrable (fun x : ℝ => ∑ m ∈ Finset.range N, b m * x ^ m) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hint_err : IntervalIntegrable (fun x : ℝ => F * x ^ N) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hint_g : IntervalIntegrable (gmIntegrand c) volume 0 1 :=
    (gmIntegrand_continuous c).intervalIntegrable 0 1
  have hsum_x : ∫ x in (0 : ℝ)..1, ∑ m ∈ Finset.range N, b m * x ^ m =
      ∑ m ∈ Finset.range N, c ^ (m + 1) / (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
    rw [integral_zero_one_poly_sum]; refine Finset.sum_congr rfl fun m _ => ?_; simp only [b]; ring
  have herr_x : ∫ x in (0 : ℝ)..1, F * x ^ N =
      c ^ (N + 1) * ((N + 1 : ℕ) : ℝ) /
        (((N.factorial : ℝ) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ) ^ 2) := by
    rw [integral_zero_one_const_mul_pow]; simp only [F]; ring
  refine ⟨?_, ?_⟩
  · rw [← hsum_x]
    exact intervalIntegral.integral_mono_on zero_le_one hint_lo hint_g fun x hx => (hterm x hx).1
  · have hle := intervalIntegral.integral_mono_on zero_le_one hint_g (hint_lo.add hint_err)
      fun x hx => (hterm x hx).2
    rwa [intervalIntegral.integral_add hint_lo hint_err, hsum_x, herr_x] at hle

private theorem gmSeries_lo_lt_one : gmSeries (8043 / 10000) < 1 := by
  refine lt_of_le_of_lt (gmSeries_bounds (c := 8043 / 10000) (by norm_num) (by norm_num) 8
    (by omega)).2 ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num

private theorem one_lt_gmSeries_hi : 1 < gmSeries (8044 / 10000) := by
  refine lt_of_lt_of_le ?_ (gmSeries_bounds (c := 8044 / 10000) (by norm_num) (by norm_num) 8
    (by omega)).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num

private theorem exists_gmC : ∃ c ∈ Set.Icc (8043 / 10000 : ℝ) (8044 / 10000), gmSeries c = 1 :=
  intermediate_value_Icc (by norm_num) gmSeries_continuous.continuousOn
    ⟨gmSeries_lo_lt_one.le, one_lt_gmSeries_hi.le⟩

/-- The Gilbert–Mosteller threshold constant `c ≈ 0.804352…`, the unique positive root of
`∫_0^1 (e^{c x} - 1) / x dx = 1`. -/
noncomputable def gmC : ℝ := exists_gmC.choose

theorem gmSeries_gmC : gmSeries gmC = 1 := exists_gmC.choose_spec.2

theorem gmC_mem_Ioo : gmC ∈ Set.Ioo (8043 / 10000 : ℝ) (8044 / 10000) := by
  obtain ⟨hmem, _⟩ := exists_gmC.choose_spec
  refine ⟨lt_of_le_of_ne hmem.1 fun h => ?_, lt_of_le_of_ne hmem.2 fun h => ?_⟩
  · have hlo := gmSeries_lo_lt_one; rw [h, gmSeries_gmC] at hlo; exact lt_irrefl _ hlo
  · have hhi := one_lt_gmSeries_hi; rw [← h, gmSeries_gmC] at hhi; exact lt_irrefl _ hhi

private theorem gmC_pos : 0 < gmC := lt_trans (by norm_num) gmC_mem_Ioo.1

/-- The limiting win-probability integral `I(c) = ∫_0^1 ∫_0^1 exp(-c v / (1 - v t)) dt dv`. -/
@[expose] noncomputable def gmLimIntegral (c : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
    if v * t < 1 then Real.exp (-c * v / (1 - v * t)) else 0

/-- The Gilbert–Mosteller constant `c_GM ≈ 0.580164…`, the limiting optimal win probability in the
full-information secretary problem. -/
@[expose] noncomputable def gilbertMostellerConst : ℝ :=
  gmLimIntegral gmC

private theorem gmSum_exp_neg_div (d : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    gmSum k (Real.exp (-d / (k : ℝ))) =
      (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, gmIntegrand d ((j : ℝ) / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by cast_linarith
  unfold gmSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 := (Finset.mem_Icc.mp hj).1
  have hjpos : (0 : ℝ) < (j : ℝ) := by cast_linarith
  rw [gmIntegrand_eq_div (div_pos hjpos hkpos).ne', ← Real.exp_natCast_mul, ← Real.exp_neg,
    show -((j : ℝ) * (-d / (k : ℝ))) = d * ((j : ℝ) / (k : ℝ)) by ring]
  field_simp [hkpos.ne', hjpos.ne']

private theorem exp_neg_gmC_div_lt_gmThreshold {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-gmC / (k : ℝ)) < gmThreshold k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by cast_linarith
  rw [← (gmSum_strictAntiOn hk).lt_iff_gt (gmThreshold_pos hk) (Real.exp_pos _),
    gmSum_gmThreshold hk, ← gmSeries_gmC, gmSum_exp_neg_div gmC hk, gmSeries_eq,
    sum_Icc_one_eq_sum_range, Finset.mul_sum]
  have htel := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun i : ℕ => (i : ℝ) / (k : ℝ)) (f := gmIntegrand gmC) (n := k) fun _ _ =>
      (gmIntegrand_continuous gmC).intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_div, div_self hkpos.ne'] at htel
  rw [← htel]
  refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hk⟩ fun i _ => ?_
  have hlt : (i : ℝ) / (k : ℝ) < ((i + 1 : ℕ) : ℝ) / (k : ℝ) := by
    gcongr; cast_linarith
  calc ∫ x in ((i : ℝ) / (k : ℝ))..(((i + 1 : ℕ) : ℝ) / (k : ℝ)), gmIntegrand gmC x
      < ∫ _ in ((i : ℝ) / (k : ℝ))..(((i + 1 : ℕ) : ℝ) / (k : ℝ)),
          gmIntegrand gmC (((i + 1 : ℕ) : ℝ) / (k : ℝ)) :=
        intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlt
          (gmIntegrand_continuous gmC).continuousOn continuousOn_const
          (fun _ hx => (gmIntegrand_strictMono_x gmC_pos).monotone hx.2)
          ⟨((i : ℝ) / (k : ℝ) + ((i + 1 : ℕ) : ℝ) / (k : ℝ)) / 2,
            ⟨by linarith, by linarith⟩, gmIntegrand_strictMono_x gmC_pos (by linarith)⟩
    _ = 1 / (k : ℝ) * gmIntegrand gmC (((i + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show ((i + 1 : ℕ) : ℝ) / (k : ℝ) - (i : ℝ) / (k : ℝ) = 1 / (k : ℝ) by push_cast; ring]

private theorem eventually_gmThreshold_lt_exp {c' : ℝ} (hc0 : 0 < c') (hc' : c' < gmC) :
    ∀ᶠ k : ℕ in atTop, gmThreshold k < Real.exp (-c' / (k : ℝ)) := by
  have hgap : 0 < 1 - gmSeries c' := by
    rw [← gmSeries_gmC]; exact sub_pos.mpr (gmSeries_strictMono hc0.le gmC_pos.le hc')
  obtain ⟨K, hK⟩ := exists_nat_gt (gmIntegrand c' 1 / (1 - gmSeries c'))
  filter_upwards [eventually_ge_atTop (max K 1)] with k hk
  have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by cast_linarith
  have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left K 1).trans hk
  rw [← (gmSum_strictAntiOn hk1).lt_iff_gt (Real.exp_pos _) (gmThreshold_pos hk1),
    gmSum_gmThreshold hk1, gmSum_exp_neg_div c' hk1]
  conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
    show k - 1 + 1 = k by omega]
  rw [mul_add, div_self hkpos.ne']
  have hbody : (1 / (k : ℝ)) *
      ∑ j ∈ Finset.Icc 1 (k - 1), gmIntegrand c' ((j : ℝ) / (k : ℝ)) ≤ gmSeries c' := by
    let g (x : ℝ) := gmIntegrand c' (x / (k : ℝ))
    have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (0 + (k : ℝ))) := fun _ _ _ _ hxy =>
      (gmIntegrand_strictMono_x hc0).monotone (div_le_div_of_nonneg_right hxy hkpos.le)
    have hsum_le := hmono.sum_le_integral
    have hint : ∫ x in (0 : ℝ)..(k : ℝ), g x = (k : ℝ) * gmSeries c' := by
      simp only [g, gmSeries_eq, intervalIntegral.integral_comp_div (gmIntegrand c') hkpos.ne',
        zero_div, div_self hkpos.ne', smul_eq_mul]
    simp only [zero_add, hint] at hsum_le
    rw [← Nat.sub_add_cancel hk1, Finset.sum_range_succ'] at hsum_le
    have hge0 : 0 ≤ g 0 := by simpa [g] using gmIntegrand_nonneg hc0.le 0
    have hsum_eq : ∑ j ∈ Finset.Icc 1 (k - 1), gmIntegrand c' ((j : ℝ) / (k : ℝ)) =
        ∑ i ∈ Finset.range (k - 1), g ↑(i + 1) := by
      rw [sum_Icc_one_eq_sum_range]
    rw [hsum_eq, one_div_mul_eq_div, div_le_iff₀ hkpos]
    simp only [Nat.cast_zero, Nat.sub_add_cancel hk1] at hsum_le
    linarith
  have htail : 1 / (k : ℝ) * gmIntegrand c' 1 < 1 - gmSeries c' := by
    have h1 := (div_lt_iff₀ hgap).mp (lt_of_lt_of_le hK hkK)
    rw [one_div_mul_eq_div, div_lt_iff₀ hkpos]; linarith
  linarith

private noncomputable def gmKernel (d v t : ℝ) : ℝ :=
  if v * t < 1 then Real.exp (-d * v / (1 - v * t)) else 0

private noncomputable def gmInner (d v : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, gmKernel d v t

private theorem gmKernel_nonneg (d v t : ℝ) : 0 ≤ gmKernel d v t := by
  unfold gmKernel; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]

private theorem gmKernel_le_one {d : ℝ} (hd : 0 ≤ d) {v t : ℝ} (hv : 0 ≤ v) (_ht : 0 ≤ t) :
    gmKernel d v t ≤ 1 := by
  unfold gmKernel; split_ifs with h
  · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
  · exact zero_le_one

private theorem gmKernel_anti_t {d : ℝ} (hd : 0 ≤ d) {v : ℝ} (hv : 0 ≤ v) :
    AntitoneOn (gmKernel d v) (Set.Icc 0 1) := by
  intro t₁ _ t₂ _ hle
  unfold gmKernel; split_ifs with h1 h2
  · refine Real.exp_le_exp.mpr ((div_le_div_iff₀ (by linarith) (by linarith)).mpr ?_)
    have hden : 1 - v * t₂ ≤ 1 - v * t₁ := by nlinarith
    nlinarith [mul_nonneg hd hv]
  · exact absurd (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hv) h1) h2
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem gmKernel_anti_v {d : ℝ} (hd : 0 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn (fun v => gmKernel d v t) (Set.Icc 0 1) := by
  intro v₁ _ v₂ _ hle
  dsimp only; unfold gmKernel; split_ifs with h1 h2
  · refine Real.exp_le_exp.mpr ((div_le_div_iff₀ (by linarith) (by linarith)).mpr ?_)
    have : -d * v₁ * (1 - v₂ * t) - -d * v₂ * (1 - v₁ * t) = d * (v₂ - v₁) := by ring
    nlinarith
  · exact absurd (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle ht) h1) h2
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem gmKernel_intervalIntegrable_t {d : ℝ} (hd : 0 ≤ d) {v : ℝ} (hv : 0 ≤ v) :
    IntervalIntegrable (gmKernel d v) volume 0 1 := by
  have h := gmKernel_anti_t hd hv
  rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h
  exact h.intervalIntegrable

private theorem gmInner_anti_v {d : ℝ} (hd : 0 ≤ d) : AntitoneOn (gmInner d) (Set.Icc 0 1) :=
  fun _ hv₁ _ hv₂ hle => intervalIntegral.integral_mono_on zero_le_one
    (gmKernel_intervalIntegrable_t hd hv₂.1) (gmKernel_intervalIntegrable_t hd hv₁.1)
    fun _ ht => gmKernel_anti_v hd ht.1 hv₁ hv₂ hle

private theorem gmInner_intervalIntegrable_on {d a b : ℝ} (hd : 0 ≤ d)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (gmInner d) volume a b :=
  ((gmInner_anti_v hd).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

private theorem gmInner_intervalIntegrable {d : ℝ} (hd : 0 ≤ d) :
    IntervalIntegrable (gmInner d) volume 0 1 :=
  gmInner_intervalIntegrable_on hd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

private theorem gmInner_bounds {d : ℝ} (hd : 0 ≤ d) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ gmInner d v ∧ gmInner d v ≤ 1 :=
  ⟨intervalIntegral.integral_nonneg zero_le_one fun _ _ => gmKernel_nonneg d v _,
    (intervalIntegral.integral_mono_on zero_le_one (gmKernel_intervalIntegrable_t hd hv)
      intervalIntegrable_const fun t ht => gmKernel_le_one hd hv ht.1).trans_eq (by simp)⟩

/-- Monotone right-Riemann sum bracket on `[0, 1]` for an antitone function bounded in `[0, 1]`. -/
private theorem antitone_riemann_bounds {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Icc 0 1))
    (h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) (h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in (0 : ℝ)..1, f x) - 1 / (m : ℝ) ≤
      (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, f ((j : ℝ) / (m : ℝ)) ∧
    (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, f ((j : ℝ) / (m : ℝ)) ≤
      ∫ x in (0 : ℝ)..1, f x := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by cast_linarith
  let g (x : ℝ) := f (x / m)
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) (0 + (m : ℝ))) := fun x hx y hy hxy =>
    hf ⟨div_nonneg hx.1 hmpos.le, (div_le_one hmpos).mpr (by simpa only [zero_add] using hx.2)⟩
       ⟨div_nonneg hy.1 hmpos.le, (div_le_one hmpos).mpr (by simpa only [zero_add] using hy.2)⟩
       (div_le_div_of_nonneg_right hxy hmpos.le)
  have hleft := hanti.integral_le_sum
  have hright := hanti.sum_le_integral
  have hint : ∫ x in (0 : ℝ)..(m : ℝ), g x = (m : ℝ) * ∫ x in (0 : ℝ)..1, f x := by
    simp only [g, intervalIntegral.integral_comp_div f hmpos.ne', zero_div, div_self hmpos.ne',
      smul_eq_mul]
  simp only [zero_add, hint] at hleft hright
  have htel := Finset.sum_range_sub (fun i : ℕ => g i) m
  rw [Finset.sum_sub_distrib, Nat.cast_zero,
    show g 0 = f 0 by simp [g], show g m = f 1 by simp [g, hmpos.ne']] at htel
  have hdiff : f 0 - f 1 ≤ 1 := by
    linarith [h1 0 ⟨le_rfl, zero_le_one⟩, h0 1 ⟨zero_le_one, le_rfl⟩]
  change (∫ x in (0 : ℝ)..1, f x) - 1 / (m : ℝ) ≤
      (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, g j ∧
    (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, g j ≤ ∫ x in (0 : ℝ)..1, f x
  rw [sum_Icc_one_eq_sum_range]
  simp only [one_div, ← div_eq_inv_mul]
  refine ⟨(le_div_iff₀ hmpos).mpr ?_,
    (div_le_iff₀ hmpos).mpr (by simpa only [mul_comm] using hright)⟩
  rw [sub_mul, inv_mul_cancel₀ hmpos.ne', mul_comm _ (m : ℝ)]; linarith

/-- The exponential double sum appearing when replacing `t_k` by `exp (-d / k)` in the exact
formula for `gmValue n 0`. -/
private noncomputable def gmExpSum (d : ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ k ∈ Finset.Icc 1 (n - 1),
      ∑ j ∈ Finset.Icc 1 k, Real.exp (-d * ((n - j : ℕ) : ℝ) / (k : ℝ)) / ((n - j : ℕ) : ℝ)

private theorem gmExpSum_bounds {d : ℝ} (hd : 0 ≤ d) {n : ℕ} (hn : 2 ≤ n) :
    gmLimIntegral d - (3 + Real.log (n : ℝ)) / (n : ℝ) ≤ gmExpSum d n ∧
      gmExpSum d n ≤ gmLimIntegral d := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Swap the order of summation: m = n - j ∈ [1, n - 1], then k ∈ [n - m, n - 1].
  have hswap : gmExpSum d n =
      (1 / (n : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (n - 1),
          (1 / (m : ℝ)) *
            ∑ j ∈ Finset.Icc 1 m,
              gmKernel d ((m : ℝ) / (n : ℝ)) ((j : ℝ) / (m : ℝ)) := by
    unfold gmExpSum; congr 1
    rw [← Finset.sum_sigma (Finset.Icc 1 (n - 1)) (fun k => Finset.Icc 1 k)
      (fun p => Real.exp (-d * ((n - p.2 : ℕ) : ℝ) / (p.1 : ℝ)) / ((n - p.2 : ℕ) : ℝ))]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (Finset.Icc 1 (n - 1)) (fun m => Finset.Icc 1 m)
      (fun q => (1 / (q.1 : ℝ)) * gmKernel d ((q.1 : ℝ) / (n : ℝ)) ((q.2 : ℝ) / (q.1 : ℝ)))]
    refine Finset.sum_nbij' (fun p : Σ _ : ℕ, ℕ => (⟨n - p.2, n - p.1⟩ : Σ _ : ℕ, ℕ))
      (fun q => ⟨n - q.2, n - q.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro ⟨k, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega
    · intro ⟨m, r⟩ hq; simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢; omega
    · intro ⟨k, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
    · intro ⟨m, r⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
    · intro ⟨k, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hkpos : (0 : ℝ) < (k : ℝ) := by cast_linarith
      have hmpos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - j by omega)
      have hprod : ((n - j : ℕ) : ℝ) / (n : ℝ) * (((n - k : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) =
          ((n - k : ℕ) : ℝ) / (n : ℝ) := by field_simp [hmpos.ne']
      have hlt : ((n - j : ℕ) : ℝ) / (n : ℝ) * (((n - k : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) < 1 := by
        rw [hprod, div_lt_one hnpos]; exact_mod_cast (show n - k < n by omega)
      have hden : 1 - ((n - j : ℕ) : ℝ) / (n : ℝ) * (((n - k : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) =
          (k : ℝ) / (n : ℝ) := by
        rw [hprod, Nat.cast_sub (by omega)]; field_simp [hnpos.ne']; ring
      unfold gmKernel
      simp only [hlt, ↓reduceIte, hden]
      rw [show -d * (((n - j : ℕ) : ℝ) / (n : ℝ)) / ((k : ℝ) / (n : ℝ)) =
        -d * ((n - j : ℕ) : ℝ) / (k : ℝ) by field_simp [hnpos.ne', hkpos.ne']]
      ring
  rw [hswap]
  have hinner_bd (m : ℕ) (hm : m ∈ Finset.Icc 1 (n - 1)) :=
    antitone_riemann_bounds (gmKernel_anti_t hd (by positivity : 0 ≤ (m : ℝ) / (n : ℝ)))
      (fun t _ => gmKernel_nonneg d _ t)
      (fun t ht => gmKernel_le_one hd (by positivity) ht.1) (Finset.mem_Icc.mp hm).1
  have houter := antitone_riemann_bounds (gmInner_anti_v hd)
    (fun _ hv => (gmInner_bounds hd hv.1).1) (fun _ hv => (gmInner_bounds hd hv.1).2)
    (m := n) (by omega)
  have hsplit_n : ∑ m ∈ Finset.Icc 1 n, gmInner d ((m : ℝ) / (n : ℝ)) =
      (∑ m ∈ Finset.Icc 1 (n - 1), gmInner d ((m : ℝ) / (n : ℝ))) + gmInner d 1 := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      show n - 1 + 1 = n by omega, div_self hnpos.ne']
  change (∫ v in (0 : ℝ)..1, gmInner d v) - (3 + Real.log (n : ℝ)) / (n : ℝ) ≤ _ ∧
    _ ≤ ∫ v in (0 : ℝ)..1, gmInner d v
  constructor
  · have hharm : ∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (n : ℝ) := by
      rw [sum_Icc_one_eq_sum_range, show n - 1 = (n - 2) + 1 by omega, Finset.sum_range_succ']
      simp only [zero_add, Nat.cast_one, div_one]
      have hstep : ∑ i ∈ Finset.range (n - 2), (1 : ℝ) / ((i + 1 + 1 : ℕ) : ℝ) ≤
          ∑ i ∈ Finset.range (n - 2),
            (Real.log ((i + 1 + 1 : ℕ) : ℝ) - Real.log ((i + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((i + 1 + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
        rw [Real.log_div h2.ne' h1.ne', inv_div] at hlog
        have heq : 1 - ((i + 1 : ℕ) : ℝ) / ((i + 1 + 1 : ℕ) : ℝ) =
            1 / ((i + 1 + 1 : ℕ) : ℝ) := by push_cast; field_simp [h2.ne']; ring
        linarith
      have htel := Finset.sum_range_sub (fun i : ℕ => Real.log ((i + 1 : ℕ) : ℝ)) (n - 2)
      simp only [zero_add, Nat.cast_one, Real.log_one, sub_zero,
        show n - 2 + 1 = n - 1 by omega] at htel
      have hlog_le : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < n - 1 by omega))
          (by exact_mod_cast Nat.sub_le n 1)
      linarith
    have hsum_lo :
        (1 / (n : ℝ)) * (∑ m ∈ Finset.Icc 1 (n - 1), gmInner d ((m : ℝ) / (n : ℝ)) -
            ∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (m : ℝ)) ≤
        (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 (n - 1),
          (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m,
            gmKernel d ((m : ℝ) / (n : ℝ)) ((j : ℝ) / (m : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => (hinner_bd m hm).1)
        (by positivity)
    have h1 := houter.1; rw [hsplit_n, mul_add] at h1
    have hmul_harm : (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (m : ℝ) ≤
        (1 + Real.log (n : ℝ)) / (n : ℝ) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hharm hnpos.le
    have hmul_g1 := mul_le_mul_of_nonneg_left (gmInner_bounds hd zero_le_one).2
      (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [mul_sub] at hsum_lo
    linarith [show (3 + Real.log (n : ℝ)) / (n : ℝ) =
      1 / (n : ℝ) + 1 / (n : ℝ) + (1 + Real.log (n : ℝ)) / (n : ℝ) by ring]
  · refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => (hinner_bd m hm).2)
      (by positivity)).trans ?_
    change 1 / (n : ℝ) * ∑ m ∈ Finset.Icc 1 (n - 1), gmInner d ((m : ℝ) / (n : ℝ)) ≤ _
    have h1 := houter.2; rw [hsplit_n, mul_add] at h1
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      (gmInner_bounds hd zero_le_one).1]

private theorem tendsto_gmExpSum {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (gmExpSum d) atTop (nhds (gmLimIntegral d)) := by
  have hlog : Tendsto (fun n : ℕ => (3 + Real.log (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (3 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp
        tendsto_natCast_atTop_atTop).congr fun n => by simp
    simpa [add_div] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => gmLimIntegral d - (3 + Real.log (n : ℝ)) / (n : ℝ))
    (h := fun _ => gmLimIntegral d)
    (by simpa using tendsto_const_nhds.sub hlog) tendsto_const_nhds
    (by filter_upwards [eventually_ge_atTop 2] with n hn; exact (gmExpSum_bounds hd hn).1)
    (by filter_upwards [eventually_ge_atTop 2] with n hn; exact (gmExpSum_bounds hd hn).2)

private theorem gmLimIntegral_sub_le {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hle : c₁ ≤ c₂)
    (hdiff : c₂ - c₁ ≤ 1) :
    0 ≤ gmLimIntegral c₁ - gmLimIntegral c₂ ∧
      gmLimIntegral c₁ - gmLimIntegral c₂ ≤ 2 * Real.sqrt (c₂ - c₁) := by
  have hc₂ : 0 ≤ c₂ := hc₁.trans hle
  have hmono_i (v : ℝ) (hv : 0 ≤ v) : gmInner c₂ v ≤ gmInner c₁ v :=
    intervalIntegral.integral_mono_on zero_le_one (gmKernel_intervalIntegrable_t hc₂ hv)
      (gmKernel_intervalIntegrable_t hc₁ hv) fun t ht => by
        unfold gmKernel; split_ifs with h
        · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith [ht.1]) (by linarith))
        · exact le_rfl
  constructor
  · exact sub_nonneg.mpr (intervalIntegral.integral_mono_on zero_le_one
      (gmInner_intervalIntegrable hc₂) (gmInner_intervalIntegrable hc₁) fun v hv => hmono_i v hv.1)
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · set δ : ℝ := Real.sqrt (c₂ - c₁)
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
      have hδ_le1 : δ ≤ 1 := Real.sqrt_le_one.mpr hdiff
      have hδ_sq : δ ^ 2 = c₂ - c₁ := Real.sq_sqrt (sub_nonneg.mpr hle)
      have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hdI : (1 - δ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hsplit (c : ℝ) (hc : 0 ≤ c) :
          gmLimIntegral c = (∫ v in (0 : ℝ)..(1 - δ), gmInner c v) +
            ∫ v in (1 - δ)..1, gmInner c v :=
        (intervalIntegral.integral_add_adjacent_intervals
          (gmInner_intervalIntegrable_on hc h0I hdI)
          (gmInner_intervalIntegrable_on hc hdI h1I)).symm
      rw [hsplit c₁ hc₁, hsplit c₂ hc₂]
      have htail : (∫ v in (1 - δ)..1, gmInner c₁ v) - (∫ v in (1 - δ)..1, gmInner c₂ v) ≤ δ := by
        have hupper : ∫ v in (1 - δ)..1, gmInner c₁ v ≤ δ :=
          (intervalIntegral.integral_mono_on (by linarith)
            (gmInner_intervalIntegrable_on hc₁ hdI h1I) intervalIntegrable_const
            fun v hv => (gmInner_bounds hc₁ (by linarith [hv.1])).2).trans_eq (by simp)
        have hlower : 0 ≤ ∫ v in (1 - δ)..1, gmInner c₂ v :=
          intervalIntegral.integral_nonneg (by linarith) fun v hv =>
            (gmInner_bounds hc₂ (by linarith [hv.1])).1
        linarith
      have hmain : (∫ v in (0 : ℝ)..(1 - δ), gmInner c₁ v) -
          (∫ v in (0 : ℝ)..(1 - δ), gmInner c₂ v) ≤ δ := by
        have hint1 := gmInner_intervalIntegrable_on hc₁ h0I hdI
        have hint2 := gmInner_intervalIntegrable_on hc₂ h0I hdI
        rw [← intervalIntegral.integral_sub hint1 hint2]
        refine (intervalIntegral.integral_mono_on (by linarith) (hint1.sub hint2)
          (intervalIntegrable_const (c := δ)) fun v hv => ?_).trans (by simp; nlinarith)
        unfold gmInner
        rw [← intervalIntegral.integral_sub (gmKernel_intervalIntegrable_t hc₁ hv.1)
          (gmKernel_intervalIntegrable_t hc₂ hv.1)]
        refine (intervalIntegral.integral_mono_on zero_le_one
          ((gmKernel_intervalIntegrable_t hc₁ hv.1).sub (gmKernel_intervalIntegrable_t hc₂ hv.1))
          (intervalIntegrable_const (c := δ)) fun t ht => ?_).trans_eq (by simp)
        have hvt : v * t ≤ 1 - δ := (mul_le_of_le_one_right hv.1 ht.2).trans hv.2
        have hlt1 : v * t < 1 := by linarith
        unfold gmKernel; simp only [hlt1, ↓reduceIte]
        set u := v / (1 - v * t)
        have hu_nn : 0 ≤ u := div_nonneg hv.1 (by linarith)
        have hu_le : u ≤ 1 / δ := (div_le_div_iff₀ (by linarith) hδ_pos).mpr (by nlinarith [hv.2])
        have hexp_diff : Real.exp (-c₁ * u) - Real.exp (-c₂ * u) ≤ (c₂ - c₁) * u := by
          have hfac : Real.exp (-c₁ * u) - Real.exp (-c₂ * u) =
              Real.exp (-c₁ * u) * (1 - Real.exp (-(c₂ - c₁) * u)) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
          rw [hfac]
          have h1 : Real.exp (-c₁ * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have h2 : 1 - Real.exp (-(c₂ - c₁) * u) ≤ (c₂ - c₁) * u := by
            linarith [Real.add_one_le_exp (-(c₂ - c₁) * u)]
          have h3 : 0 ≤ 1 - Real.exp (-(c₂ - c₁) * u) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
          nlinarith
        rw [show -c₁ * v / (1 - v * t) = -c₁ * u by ring,
          show -c₂ * v / (1 - v * t) = -c₂ * u by ring]
        calc Real.exp (-c₁ * u) - Real.exp (-c₂ * u)
            ≤ (c₂ - c₁) * u := hexp_diff
          _ ≤ (c₂ - c₁) * (1 / δ) := mul_le_mul_of_nonneg_left hu_le (by linarith)
          _ = δ := by rw [← hδ_sq]; field_simp [hδ_pos.ne']
      linarith

/-- **Gilbert–Mosteller asymptotic limit** ([GilbertMosteller1966]): as `n → ∞`, the optimal
full-information win probability `gmValue n 0` converges to `gilbertMostellerConst`. -/
theorem tendsto_gmValue_zero :
    Tendsto (fun n : ℕ => gmValue n 0) atTop (nhds gilbertMostellerConst) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hexp_pow (d : ℝ) (k m : ℕ) :
      Real.exp (-d * (m : ℝ) / (k : ℝ)) = Real.exp (-d / (k : ℝ)) ^ m := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  -- Lower bound: gmValue n 0 ≥ gmExpSum gmC n for all n ≥ 1.
  have hlo : ∀ᶠ n : ℕ in atTop, gilbertMostellerConst - ε < gmValue n 0 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_gmExpSum gmC_pos.le) ε hε
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hdist := abs_lt.mp (by simpa [Real.dist_eq] using hN n ((le_max_left N 1).trans hn))
    have hge : gmExpSum gmC n ≤ gmValue n 0 := by
      rw [gmValue_zero_eq_sum hn1]
      have hsum : gmExpSum gmC n ≤ (1 / (n : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
          Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (by positivity))
          (by positivity)
        rw [hexp_pow]
        exact pow_le_pow_left₀ (Real.exp_pos _).le
          (exp_neg_gmC_div_lt_gmThreshold (Finset.mem_Icc.mp hk).1).le _
      linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
    unfold gilbertMostellerConst; linarith [hdist.1]
  -- Upper bound: pick c' < gmC so gmLimIntegral c' < gmLimIntegral gmC + ε / 3.
  let δ : ℝ := min (gmC / 2) (min 1 ((ε / 6) ^ 2))
  have hδ_pos : 0 < δ := lt_min (by linarith [gmC_pos]) (lt_min zero_lt_one (by positivity))
  let c' : ℝ := gmC - δ
  have hc'_pos : 0 < c' := by linarith [min_le_left (gmC / 2) (min 1 ((ε / 6) ^ 2)), gmC_pos]
  have hlim_close : gmLimIntegral c' ≤ gilbertMostellerConst + ε / 3 := by
    have hbd := (gmLimIntegral_sub_le hc'_pos.le (by linarith)
      (by linarith [(min_le_right (gmC / 2) (min 1 ((ε / 6) ^ 2))).trans (min_le_left _ _)])).2
    have hsqrt : Real.sqrt (gmC - c') ≤ ε / 6 :=
      (Real.sqrt_le_sqrt (by linarith [(min_le_right (gmC / 2)
        (min 1 ((ε / 6) ^ 2))).trans (min_le_right _ _)])).trans_eq (Real.sqrt_sq (by positivity))
    unfold gilbertMostellerConst; linarith
  have hhi : ∀ᶠ n : ℕ in atTop, gmValue n 0 < gilbertMostellerConst + ε := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_gmThreshold_lt_exp hc'_pos (by linarith))
    obtain ⟨M, hM⟩ := exists_nat_gt ((1 + (K : ℝ) ^ 2) / (ε / 3))
    filter_upwards [eventually_ge_atTop (max (2 * K + 2) (M + K + 2))] with n hn
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by cast_linarith
    have hnk_pos : (0 : ℝ) < ((n - K : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - K by omega)
    rw [gmValue_zero_eq_sum hn1,
      ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n - 1)) (· < K), mul_add]
    have hhead : (1 / (n : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (· < K),
            ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) ≤
        (K : ℝ) ^ 2 / ((n - K : ℕ) : ℝ) := by
      have hterm_le (k : ℕ) (hk : k ∈ (Finset.Icc 1 (n - 1)).filter (· < K)) :
          ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) ≤
            (K : ℝ) / ((n - K : ℕ) : ℝ) := by
        have hkK : k < K := (Finset.mem_filter.mp hk).2
        have hsum_le := Finset.sum_le_card_nsmul (Finset.Icc 1 k)
          (fun j => gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ)) (1 / ((n - K : ℕ) : ℝ))
          fun j hj => by
            have hjk := (Finset.mem_Icc.mp hj).2
            exact (div_le_div_of_nonneg_right
              (pow_le_one₀ (gmThreshold_nonneg k) (gmThreshold_lt_one k).le)
              (Nat.cast_nonneg _)).trans
              (one_div_le_one_div_of_le hnk_pos (by exact_mod_cast (show n - K ≤ n - j by omega)))
        rw [Nat.card_Icc, nsmul_eq_mul, mul_one_div, Nat.add_sub_cancel] at hsum_le
        exact hsum_le.trans (div_le_div_of_nonneg_right (by cast_linarith) hnk_pos.le)
      have hcard : ((Finset.Icc 1 (n - 1)).filter (· < K)).card ≤ K :=
        (Finset.card_le_card fun _ hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2).trans_eq
          (Finset.card_range K)
      have houter := Finset.sum_le_card_nsmul _ _ ((K : ℝ) / ((n - K : ℕ) : ℝ)) hterm_le
      rw [nsmul_eq_mul] at houter
      exact (mul_le_mul (by rw [div_le_one hnpos]; cast_linarith) houter
        (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun _ _ =>
          div_nonneg (pow_nonneg (gmThreshold_nonneg k) _) (by positivity)) zero_le_one).trans
        (by rw [one_mul]; calc _ ≤ (K : ℝ) * ((K : ℝ) / ((n - K : ℕ) : ℝ)) := by gcongr
            _ = _ := by ring)
    have htail : (1 / (n : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k => ¬ k < K),
            ∑ j ∈ Finset.Icc 1 k, gmThreshold k ^ (n - j) / ((n - j : ℕ) : ℝ) ≤
        gmLimIntegral c' :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
        Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (by
          rw [hexp_pow]
          exact pow_le_pow_left₀ (gmThreshold_nonneg k)
            (hK k (not_lt.mp (Finset.mem_filter.mp hk).2)).le _) (by positivity))
        (by positivity)).trans <|
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => div_nonneg (Real.exp_pos _).le (by positivity))
        (by positivity)).trans (gmExpSum_bounds hc'_pos.le (by omega)).2
    have h1 : 1 / (n : ℝ) ≤ 1 / ((n - K : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hnk_pos (by exact_mod_cast Nat.sub_le n K)
    have hM' := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 3)).mp
      (hM.trans (show (M : ℝ) < ((n - K : ℕ) : ℝ) by exact_mod_cast (show M < n - K by omega)))
    have h2 : (1 + (K : ℝ) ^ 2) / ((n - K : ℕ) : ℝ) < ε / 3 :=
      (div_lt_iff₀ hnk_pos).mpr (by linarith)
    linarith [show 1 / ((n - K : ℕ) : ℝ) + (K : ℝ) ^ 2 / ((n - K : ℕ) : ℝ) =
      (1 + (K : ℝ) ^ 2) / ((n - K : ℕ) : ℝ) by ring]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlo.and hhi)
  exact ⟨N, fun n hn => by
    rw [Real.dist_eq, abs_lt]; obtain ⟨h1, h2⟩ := hN n hn; exact ⟨by linarith, by linarith⟩⟩

/-- For every `n ≥ 1`, the optimal full-information win probability is at least
`gilbertMostellerConst`. -/
theorem gilbertMostellerConst_le_gmValue_zero {n : ℕ} (hn : 1 ≤ n) :
    gilbertMostellerConst ≤ gmValue n 0 := by
  refine le_of_tendsto tendsto_gmValue_zero ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact gmValue_zero_antitoneOn hn (hn.trans hm) hm

/-! ### Finite-`M` reduction of `gmLimIntegral` and rigorous numeric bracket `(0.58, 0.581)` -/

private theorem intervalIntegrable_exp_div {c a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / w) volume a b :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
    continuousOn_id fun _ hw =>
      (lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hw).1).ne').intervalIntegrable

private theorem intervalIntegrable_exp_div_sq {c a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / w ^ 2) volume a b :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
    (continuousOn_pow 2) fun _ hw =>
      pow_ne_zero 2 (lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hw).1).ne').intervalIntegrable

private theorem intervalIntegrable_exp_div_one_add {c a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / (1 + w)) volume a b :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
    (continuousOn_const.add continuousOn_id) fun w hw => by
      have := (Set.uIcc_of_le hab ▸ hw).1; change 1 + w ≠ 0; linarith).intervalIntegrable

private theorem integral_exp_div_one_add (c a b : ℝ) :
    ∫ w in a..b, Real.exp (-c * w) / (1 + w) =
      Real.exp c * ∫ u in (a + 1)..(b + 1), Real.exp (-c * u) / u := by
  rw [← intervalIntegral.integral_comp_add_right (fun u : ℝ => Real.exp (-c * u) / u) (1 : ℝ),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w _ => ?_
  rw [mul_div_assoc', ← Real.exp_add]
  congr 1
  · congr 1; ring
  · ring

/-- For every `c > 0` and `v ∈ (0, 1)`, the 1D substitution `w = v / (1 - v t)` transforms
`gmInner c v = ∫_0^1 exp(-c v / (1 - v t)) dt` into `∫_v^{v / (1 - v)} exp(-c w) / w² dw`. -/
private theorem gmInner_eq_integral_inv_sq {c v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    gmInner c v = ∫ w in v..(v / (1 - v)), Real.exp (-c * w) / w ^ 2 := by
  have h1mv : 0 < 1 - v := sub_pos.mpr hv1
  have hv_le : v ≤ v / (1 - v) := (le_div_iff₀ h1mv).mpr (by nlinarith)
  have hcongr : gmInner c v = ∫ t in (0 : ℝ)..1, Real.exp (-c * v / (1 - v * t)) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp [gmKernel, show v * t < 1 by nlinarith [ht.2]]
  rw [hcongr]
  let φ : ℝ → ℝ := fun w => 1 / v - 1 / w
  have hφ1 : φ (v / (1 - v)) = 1 := by simp only [φ]; field_simp [hv0.ne', h1mv.ne']; ring
  have hderiv : ∀ w ∈ Set.uIcc v (v / (1 - v)), HasDerivAt φ (1 / w ^ 2) w := fun w hw => by
    have hw0 : w ≠ 0 := (lt_of_lt_of_le hv0 (Set.uIcc_of_le hv_le ▸ hw).1).ne'
    exact (((hasDerivAt_const w (1 / v)).sub (hasDerivAt_inv hw0)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by simp [φ, one_div])).congr_deriv (by ring)
  have hcont_deriv : ContinuousOn (fun w : ℝ => 1 / w ^ 2) (Set.uIcc v (v / (1 - v))) :=
    continuousOn_const.div (continuousOn_pow 2) fun _ hw =>
      pow_ne_zero 2 (lt_of_lt_of_le hv0 (Set.uIcc_of_le hv_le ▸ hw).1).ne'
  have hcont_f : ContinuousOn (fun t : ℝ => Real.exp (-c * v / (1 - v * t)))
      (φ '' Set.uIcc v (v / (1 - v))) :=
    Real.continuous_exp.comp_continuousOn <| continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) <| by
      rintro t ⟨w, hw, rfl⟩
      have hw_pos : 0 < w := lt_of_lt_of_le hv0 (Set.uIcc_of_le hv_le ▸ hw).1
      rw [show 1 - v * φ w = v / w by simp only [φ]; field_simp [hv0.ne', hw_pos.ne']; ring]
      exact (div_pos hv0 hw_pos).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := v) (b := v / (1 - v))
    (f := φ) (f' := fun w => 1 / w ^ 2) (g := fun t => Real.exp (-c * v / (1 - v * t)))
    hderiv hcont_deriv hcont_f
  rw [show φ v = 0 by simp [φ], hφ1] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun w hw => ?_
  have hw_pos : 0 < w := lt_of_lt_of_le hv0 (Set.uIcc_of_le hv_le ▸ hw).1
  dsimp only [Function.comp_apply]
  rw [show -c * v / (1 - v * φ w) = -c * w by
    simp only [φ]; field_simp [hv0.ne', hw_pos.ne']; ring]
  ring

/-- Finite-cutoff `1D` approximation to `gmLimIntegral c`:
`gmFiniteIntegral c M = ∫_0^1 e^{-c w} / (1 + w) dw + ∫_1^M e^{-c w} / (w² (1 + w)) dw`. -/
private noncomputable def gmFiniteIntegral (c M : ℝ) : ℝ :=
  (∫ w in (0 : ℝ)..1, Real.exp (-c * w) / (1 + w)) +
    ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / (w ^ 2 * (1 + w))

/-- Swapping the integrals after substituting `w = v / (1 - v * t)` yields a density whose
width at `w > 0` is `min w 1 - w / (1 + w)`. -/
private theorem gmLimIntegral_lintegral {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (gmLimIntegral c) =
      ∫⁻ w in Set.Ioi (0 : ℝ), ENNReal.ofReal (if w ≤ 1 then Real.exp (-c * w) / (1 + w)
        else Real.exp (-c * w) / (w ^ 2 * (1 + w))) := by
  let D : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 < p.1 / (1 - p.1)}
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.div (measurable_const.sub measurable_fst)))
  let f (w : ℝ) := Real.exp (-c * w) / w ^ 2
  have hf : Measurable f := by unfold f; fun_prop
  let F := D.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (f p.2))
  have hF : Measurable F := (ENNReal.measurable_ofReal.comp (hf.comp measurable_snd)).indicator hD
  change ENNReal.ofReal (∫ v in (0 : ℝ)..1, gmInner c v) = _
  rw [ofReal_intervalIntegral_eq_lintegral zero_le_one (gmInner_intervalIntegrable hc)
    (fun v hv => (gmInner_bounds hc hv.1.le).1)]
  calc
    _ = ∫⁻ v in Set.Ioo (0 : ℝ) 1, ∫⁻ w in Set.Ioi (0 : ℝ), F (v, w) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      have hvd : v ≤ v / (1 - v) := (le_div_iff₀ (by linarith [hv.2])).mpr (by nlinarith [hv.1])
      have hsection : {w : ℝ | (v, w) ∈ D} ∩ Set.Ioi 0 = Set.Ioo v (v / (1 - v)) := by
        ext w; exact ⟨And.left, fun hw => ⟨hw, hv.1.trans hw.1⟩⟩
      change ENNReal.ofReal (gmInner c v) =
        ∫⁻ w in Set.Ioi (0 : ℝ), ({w : ℝ | (v, w) ∈ D}).indicator (fun w => ENNReal.ofReal (f w)) w
      rw [setLIntegral_indicator (show MeasurableSet {w : ℝ | (v, w) ∈ D} from
            hD.preimage (measurable_const.prodMk measurable_id)),
        hsection, gmInner_eq_integral_inv_sq hv.1 hv.2]
      exact ofReal_intervalIntegral_eq_lintegral hvd (intervalIntegrable_exp_div_sq hv.1 hvd)
        fun w _ => div_nonneg (Real.exp_pos _).le (sq_nonneg w)
    _ = ∫⁻ w in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) 1, F (v, w) := by
      rw [← lintegral_prod F hF.aemeasurable, lintegral_prod_symm F hF.aemeasurable]
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      have hw1 : 0 < 1 + w := by linarith [Set.mem_Ioi.mp hw]
      have hsection : {v : ℝ | (v, w) ∈ D} ∩ Set.Ioo 0 1 = Set.Ioo (w / (1 + w)) (min w 1) := by
        ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, D, Set.mem_Ioo, lt_min_iff]
        constructor
        · rintro ⟨⟨hvw, hwv⟩, _, hv1⟩
          rw [lt_div_iff₀ (by linarith)] at hwv
          exact ⟨(div_lt_iff₀ hw1).mpr (by linarith), hvw, hv1⟩
        · rintro ⟨hlb, hvw, hv1⟩
          have hv0 := (div_pos hw hw1).trans hlb
          rw [div_lt_iff₀ hw1] at hlb
          exact ⟨⟨hvw, (lt_div_iff₀ (by linarith)).mpr (by linarith)⟩, hv0, hv1⟩
      change (∫⁻ v in Set.Ioo (0 : ℝ) 1,
        ({v : ℝ | (v, w) ∈ D}).indicator (fun _ => ENNReal.ofReal (f w)) v) = _
      rw [setLIntegral_indicator (show MeasurableSet {v : ℝ | (v, w) ∈ D} from
            hD.preimage (measurable_id.prodMk measurable_const)),
        hsection, setLIntegral_const, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (by unfold f; positivity)]
      congr 1; unfold f; split_ifs with h
      · rw [min_eq_left h]; field_simp [hw.ne', hw1.ne']; ring
      · rw [min_eq_right (le_of_not_ge h)]; field_simp [hw.ne', hw1.ne']; ring

/-- The tail of the swapped integral is bounded by integrating
`exp (-c * M) / ((1 + M) * w ^ 2)` over `w > M`. -/
private theorem gmLimIntegral_finite_bracket {c M : ℝ} (hc : 0 < c) (hM : 1 < M) :
    gmFiniteIntegral c M ≤ gmLimIntegral c ∧
      gmLimIntegral c ≤ gmFiniteIntegral c M + Real.exp (-c * M) / (M * (M + 1)) := by
  let f (w : ℝ) := Real.exp (-c * w) / (1 + w)
  let g (w : ℝ) := Real.exp (-c * w) / (w ^ 2 * (1 + w))
  have hf : IntervalIntegrable f volume 0 1 := intervalIntegrable_exp_div_one_add le_rfl zero_le_one
  have hg : IntervalIntegrable g volume 1 M :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      ((continuousOn_pow 2).mul (continuousOn_const.add continuousOn_id)) fun w hw => by
        have := (Set.uIcc_of_le hM.le ▸ hw).1
        exact mul_ne_zero (pow_ne_zero 2 (by linarith))
          (show 1 + w ≠ 0 by linarith)).intervalIntegrable
  have hnonneg_f (w : ℝ) (hw : 0 ≤ w) : 0 ≤ f w := by unfold f; positivity
  have hnonneg_g (w : ℝ) (hw : 0 ≤ w) : 0 ≤ g w := by unfold g; positivity
  have hfin_nn : 0 ≤ gmFiniteIntegral c M :=
    add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun w hw => hnonneg_f w hw.1)
      (intervalIntegral.integral_nonneg hM.le fun w hw => hnonneg_g w (zero_le_one.trans hw.1))
  have hlim_nn : 0 ≤ gmLimIntegral c :=
    intervalIntegral.integral_nonneg zero_le_one fun _ hv => (gmInner_bounds hc.le hv.1).1
  have hsplit : ENNReal.ofReal (gmLimIntegral c) =
      ENNReal.ofReal (gmFiniteIntegral c M) + ∫⁻ w in Set.Ioi M, ENNReal.ofReal (g w) := by
    rw [gmLimIntegral_lintegral hc.le, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same,
      ← Set.Ioc_union_Ioi_eq_Ioi hM.le,
      lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    have hfirst : ∫⁻ w in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (if w ≤ 1 then f w else g w) =
        ENNReal.ofReal (∫ w in (0 : ℝ)..1, f w) := by
      rw [ofReal_intervalIntegral_eq_lintegral zero_le_one hf (fun w hw => hnonneg_f w hw.1.le),
        setLIntegral_congr (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))]
      exact setLIntegral_congr_fun measurableSet_Ioc fun _ hw => by rw [ite_eq_left hw.2]
    have hsecond : ∫⁻ w in Set.Ioc (1 : ℝ) M, ENNReal.ofReal (if w ≤ 1 then f w else g w) =
        ENNReal.ofReal (∫ w in (1 : ℝ)..M, g w) := by
      rw [ofReal_intervalIntegral_eq_lintegral hM.le hg
        (fun w hw => hnonneg_g w (zero_le_one.trans hw.1.le)), setLIntegral_congr Ioo_ae_eq_Ioc]
      exact setLIntegral_congr_fun measurableSet_Ioc fun _ hw => by rw [ite_eq_right hw.1.not_ge]
    have hthird : ∫⁻ w in Set.Ioi M, ENNReal.ofReal (if w ≤ 1 then f w else g w) =
        ∫⁻ w in Set.Ioi M, ENNReal.ofReal (g w) :=
      setLIntegral_congr_fun measurableSet_Ioi fun _ hw => by rw [ite_eq_right (hM.trans hw).not_ge]
    change (∫⁻ w in Set.Ioc (0 : ℝ) 1, _) + ((∫⁻ w in Set.Ioc (1 : ℝ) M, _) +
      (∫⁻ w in Set.Ioi M, _)) = _
    rw [hfirst, hsecond, hthird, ← add_assoc, ← ENNReal.ofReal_add
      (intervalIntegral.integral_nonneg zero_le_one fun w hw => hnonneg_f w hw.1)
      (intervalIntegral.integral_nonneg hM.le fun w hw => hnonneg_g w (zero_le_one.trans hw.1))]
    rfl
  have hM0 : 0 < M := zero_lt_one.trans hM
  let A := Real.exp (-c * M) / (M + 1)
  have htail : ∫⁻ w in Set.Ioi M, ENNReal.ofReal (g w) ≤
      ENNReal.ofReal (Real.exp (-c * M) / (M * (M + 1))) := by
    calc
      _ ≤ ∫⁻ w in Set.Ioi M, ENNReal.ofReal (A * w ^ (-2 : ℝ)) :=
        setLIntegral_mono_ae' measurableSet_Ioi <| Eventually.of_forall fun w hw => by
          have hw0 : 0 < w := hM0.trans hw
          rw [Real.rpow_neg hw0.le, Real.rpow_ofNat, ← div_eq_mul_inv]
          refine ENNReal.ofReal_le_ofReal ?_
          unfold g A; rw [mul_comm (w ^ 2), ← div_div]
          exact div_le_div_of_nonneg_right
            ((div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity)
              (by linarith [hw.le])).trans (div_le_div_of_nonneg_right
              (Real.exp_le_exp.mpr (by nlinarith [hw.le])) (by positivity))) (sq_nonneg w)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM0).const_mul A)]
        · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM0]
          norm_num only [Real.rpow_neg_one, neg_add_cancel, div_neg, neg_div, neg_neg, A]
          congr 1; field_simp [hM0.ne', (show M + 1 ≠ 0 by positivity)]
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
          exact mul_nonneg (by unfold A; positivity) (Real.rpow_nonneg (hM0.trans hw).le _)
  exact ⟨(ENNReal.ofReal_le_ofReal_iff hlim_nn).mp (hsplit ▸ le_self_add),
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg hfin_nn (by positivity))).mp <| by
      rw [hsplit, ENNReal.ofReal_add hfin_nn (by positivity)]; exact add_le_add_right htail _⟩

/-- Exact partial-fractions + integration-by-parts identity rewriting `gmFiniteIntegral c M` in
terms of the finite exponential integral `∫_1^M e^{-c w} / w dw`. -/
private theorem gmFiniteIntegral_eq {c M : ℝ} (_hc : 0 < c) (hM : 1 < M) :
    gmFiniteIntegral c M =
      Real.exp (-c) - Real.exp (-c * M) / M +
        (Real.exp c - c - 1) * (∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w) +
        Real.exp c * (∫ w in M..(M + 1), Real.exp (-c * w) / w) := by
  have hint_sq := intervalIntegrable_exp_div_sq (c := c) zero_lt_one hM.le
  have hint_E1M := intervalIntegrable_exp_div (c := c) zero_lt_one hM.le
  -- Integration by parts: ∫_1^M e^{-c w}/w² dw = e^{-c} - e^{-c M}/M - c * ∫_1^M e^{-c w}/w dw.
  have hibp : ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w ^ 2 =
      Real.exp (-c) - Real.exp (-c * M) / M -
        c * ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w := by
    have hderiv : ∀ w ∈ Set.uIcc (1 : ℝ) M,
        HasDerivAt (fun u : ℝ => -(Real.exp (-c * u) / u))
          (Real.exp (-c * w) / w ^ 2 + c * (Real.exp (-c * w) / w)) w := fun w hw => by
      have hw0 : w ≠ 0 := (lt_of_lt_of_le zero_lt_one (Set.uIcc_of_le hM.le ▸ hw).1).ne'
      have h1 : HasDerivAt (fun u : ℝ => -c * u) (-c) w := by
        simpa using (hasDerivAt_id' w).const_mul (-c)
      exact (h1.exp.fun_div (hasDerivAt_id' w) hw0).fun_neg.congr_deriv (by field_simp [hw0]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hint_sq.add (hint_E1M.const_mul c))
    rw [intervalIntegral.integral_add hint_sq (hint_E1M.const_mul c),
      intervalIntegral.integral_const_mul, mul_one, div_one] at hftc
    linarith
  -- Partial fractions: 1 / (w² (1 + w)) = 1 / w² - 1 / w + 1 / (1 + w).
  have hpf : ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / (w ^ 2 * (1 + w)) =
      (∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w ^ 2) -
        (∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w) +
        ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / (1 + w) := by
    have hint_1w := intervalIntegrable_exp_div_one_add (c := c) zero_le_one hM.le
    rw [← intervalIntegral.integral_sub hint_sq hint_E1M,
      ← intervalIntegral.integral_add (hint_sq.sub hint_E1M) hint_1w]
    refine intervalIntegral.integral_congr fun w hw => ?_
    have hw1 : 1 ≤ w := (Set.uIcc_of_le hM.le ▸ hw).1
    field_simp [show w ≠ 0 by linarith, show 1 + w ≠ 0 by linarith]; ring
  unfold gmFiniteIntegral
  rw [hpf, hibp, integral_exp_div_one_add c 0 1, integral_exp_div_one_add c 1 M]
  norm_num only
  have hmerge := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_div (c := c) (a := 1) (b := 2) zero_lt_one (by norm_num))
    (intervalIntegrable_exp_div (c := c) (a := 2) (b := M + 1) (by norm_num) (by linarith))).trans
    (intervalIntegral.integral_add_adjacent_intervals hint_E1M
      (intervalIntegrable_exp_div (c := c) (a := M) (b := M + 1)
        (zero_lt_one.trans hM) (by linarith))).symm
  linarith [congrArg (Real.exp c * ·) hmerge]

/-- Cubic Taylor polynomial of `1 / w` around `m`, with remainder
`1 / w - invTaylor m w = (w - m)⁴ / (w · m⁴) ≥ 0` on `w > 0`. -/
private noncomputable def invTaylor (m w : ℝ) : ℝ :=
  1 / m - (w - m) / m ^ 2 + (w - m) ^ 2 / m ^ 3 - (w - m) ^ 3 / m ^ 4

/-- Exact antiderivative factor `Q(c, m, w)` satisfying
`d/dw (-e^{-c w} Q(c, m, w)) = e^{-c w} invTaylor m w`. -/
private noncomputable def invTaylorAnti (c m w : ℝ) : ℝ :=
  let u := w - m
  let p0 := 1 / m - u / m ^ 2 + u ^ 2 / m ^ 3 - u ^ 3 / m ^ 4
  let p1 := -1 / m ^ 2 + 2 * u / m ^ 3 - 3 * u ^ 2 / m ^ 4
  let p2 := 2 / m ^ 3 - 6 * u / m ^ 4
  let p3 := -6 / m ^ 4
  p0 / c + p1 / c ^ 2 + p2 / c ^ 3 + p3 / c ^ 4

/-- On any interval `[a, b]` with `0 < a ≤ b` and midpoint `m = (a + b) / 2`, the exponential
integral `∫_a^b e^{-c w} / w dw` is rigorously bracketed by evaluating `invTaylorAnti` at `a, b`
plus the `4`-th order remainder `((b - a)/2)⁴ / (a m⁴) · (e^{-c a} - e^{-c b}) / c`. -/
private theorem expInt_subinterval_bounds {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) :
    let m := (a + b) / 2
    let main := invTaylorAnti c m a * Real.exp (-c * a) -
      invTaylorAnti c m b * Real.exp (-c * b)
    let err := ((b - a) / 2) ^ 4 / (a * m ^ 4) *
      ((Real.exp (-c * a) - Real.exp (-c * b)) / c)
    main ≤ ∫ w in a..b, Real.exp (-c * w) / w ∧
      ∫ w in a..b, Real.exp (-c * w) / w ≤ main + err := by
  intro m main err
  have hm : 0 < m := by simp only [m]; linarith
  have hderiv : ∀ w ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -(invTaylorAnti c m t * Real.exp (-c * t)))
        (Real.exp (-c * w) * invTaylor m w) w := fun w _ => by
    have hu : HasDerivAt (fun t : ℝ => t - m) 1 w := (hasDerivAt_id' w).sub_const m
    have hp0 : HasDerivAt (fun t : ℝ => 1 / m - (t - m) / m ^ 2 + (t - m) ^ 2 / m ^ 3 -
        (t - m) ^ 3 / m ^ 4)
        (-1 / m ^ 2 + 2 * (w - m) / m ^ 3 - 3 * (w - m) ^ 2 / m ^ 4) w :=
      ((((hasDerivAt_const w (1 / m)).sub (hu.div_const (m ^ 2))).add
        ((hu.pow 2).div_const (m ^ 3))).sub ((hu.pow 3).div_const (m ^ 4))).congr_deriv (by ring)
    have hp1 : HasDerivAt (fun t : ℝ => -1 / m ^ 2 + 2 * (t - m) / m ^ 3 -
        3 * (t - m) ^ 2 / m ^ 4) (2 / m ^ 3 - 6 * (w - m) / m ^ 4) w :=
      (((hasDerivAt_const w (-1 / m ^ 2)).add ((hu.const_mul 2).div_const (m ^ 3))).sub
        (((hu.pow 2).const_mul 3).div_const (m ^ 4))).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun t : ℝ => 2 / m ^ 3 - 6 * (t - m) / m ^ 4) (-6 / m ^ 4) w :=
      ((hasDerivAt_const w (2 / m ^ 3)).sub ((hu.const_mul 6).div_const (m ^ 4))).congr_deriv
        (by ring)
    have hQ : HasDerivAt (invTaylorAnti c m) _ w :=
      (((hp0.div_const c).add (hp1.div_const (c ^ 2))).add (hp2.div_const (c ^ 3))).add
        (hasDerivAt_const w ((-6 / m ^ 4) / c ^ 4))
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (-c * Real.exp (-c * w)) w := by
      simpa [mul_comm] using ((hasDerivAt_id w).const_mul (-c)).exp
    refine (hQ.mul hexp).neg.congr_deriv ?_
    unfold invTaylorAnti invTaylor; field_simp [hc.ne', hm.ne']; ring
  have hint_P : IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) * invTaylor m w) volume a b := by
    unfold invTaylor; exact (by fun_prop : Continuous _).intervalIntegrable a b
  have hmain_eq : ∫ w in a..b, Real.exp (-c * w) * invTaylor m w = main := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_P]; simp only [main]; ring
  have hint_E := intervalIntegrable_exp_div (c := c) ha hab
  have hint_exp : IntervalIntegrable (fun w : ℝ => Real.exp (-c * w)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hJ0 : ∫ w in a..b, Real.exp (-c * w) = (Real.exp (-c * a) - Real.exp (-c * b)) / c := by
    rw [integral_exp_mul (neg_ne_zero.mpr hc.ne')]; ring
  have hrem_id (w : ℝ) (hw : w ≠ 0) : 1 / w - invTaylor m w = (w - m) ^ 4 / (w * m ^ 4) := by
    unfold invTaylor; field_simp [hw, hm.ne']; ring
  constructor
  · rw [← hmain_eq]
    refine intervalIntegral.integral_mono_on hab hint_P hint_E fun w hw => ?_
    have hwpos : 0 < w := lt_of_lt_of_le ha hw.1
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left
      (by linarith [hrem_id w hwpos.ne', show (0 : ℝ) ≤ (w - m) ^ 4 / (w * m ^ 4) by positivity])
      (Real.exp_pos _).le
  · have hRHS_eq : main + err =
        ∫ w in a..b, (Real.exp (-c * w) * invTaylor m w +
          ((b - a) / 2) ^ 4 / (a * m ^ 4) * Real.exp (-c * w)) := by
      rw [intervalIntegral.integral_add hint_P (hint_exp.const_mul _),
        intervalIntegral.integral_const_mul, hmain_eq, hJ0]
    rw [hRHS_eq]
    refine intervalIntegral.integral_mono_on hab hint_E (hint_P.add (hint_exp.const_mul _))
      fun w hw => ?_
    have hwpos : 0 < w := lt_of_lt_of_le ha hw.1
    have habs : |w - m| ≤ (b - a) / 2 := abs_le.mpr ⟨by simp only [m]; linarith [hw.1],
      by simp only [m]; linarith [hw.2]⟩
    have hpow4 : (w - m) ^ 4 ≤ ((b - a) / 2) ^ 4 := by
      rw [show (w - m) ^ 4 = |w - m| ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 4
    have hrem_le : (w - m) ^ 4 / (w * m ^ 4) ≤ ((b - a) / 2) ^ 4 / (a * m ^ 4) :=
      (div_le_div_of_nonneg_right hpow4 (by positivity)).trans (by gcongr; exact hw.1)
    have hmul := mul_le_mul_of_nonneg_left
      (show 1 / w ≤ invTaylor m w + ((b - a) / 2) ^ 4 / (a * m ^ 4) by
        linarith [hrem_id w hwpos.ne']) (Real.exp_pos (-c * w)).le
    linarith [show Real.exp (-c * w) / w = Real.exp (-c * w) * (1 / w) by ring]

private theorem mul_bracket_eval {q x lo hi : ℝ} (hx : lo ≤ x ∧ x ≤ hi) :
    (if 0 ≤ q then q * lo else q * hi) ≤ q * x ∧ q * x ≤ (if 0 ≤ q then q * hi else q * lo) := by
  constructor <;> split_ifs with h
  · exact mul_le_mul_of_nonneg_left hx.1 h
  · exact mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge h)
  · exact mul_le_mul_of_nonneg_left hx.2 h
  · exact mul_le_mul_of_nonpos_left hx.1 (le_of_not_ge h)

/-- Unified rational bracket for `gmLimIntegral c` at a concrete `c > 0` given rational bounds
`e_lo ≤ exp (c / 2) ≤ e_hi`. -/
private theorem gmLimIntegral_rat_bracket {c e_lo e_hi : ℝ} (hc : 0 < c) (he0 : 0 < e_lo)
    (he_lo : e_lo ≤ Real.exp (c / 2)) (he_hi : Real.exp (c / 2) ≤ e_hi)
    (hcoeff_pos : 0 ≤ e_lo ^ 2 - c - 1) :
    let r_lo := 1 / e_hi
    let r_hi := 1 / e_lo
    let segLo (a b : ℝ) (ka kb : ℕ) :=
      let m := (a + b) / 2
      let qa := invTaylorAnti c m a
      let qb := invTaylorAnti c m b
      (if 0 ≤ qa then qa * r_lo ^ ka else qa * r_hi ^ ka) -
        (if 0 ≤ qb then qb * r_hi ^ kb else qb * r_lo ^ kb)
    let segHi (a b : ℝ) (ka kb : ℕ) :=
      let m := (a + b) / 2
      let qa := invTaylorAnti c m a
      let qb := invTaylorAnti c m b
      (if 0 ≤ qa then qa * r_hi ^ ka else qa * r_lo ^ ka) -
        (if 0 ≤ qb then qb * r_lo ^ kb else qb * r_hi ^ kb) +
        ((b - a) / 2) ^ 4 / (a * m ^ 4) * ((r_hi ^ ka - r_lo ^ kb) / c)
    let E_lo := segLo 1 (3 / 2) 2 3 + segLo (3 / 2) 2 3 4 + segLo 2 3 4 6 +
      segLo 3 5 6 10 + segLo 5 9 10 18
    let E_hi := segHi 1 (3 / 2) 2 3 + segHi (3 / 2) 2 3 4 + segHi 2 3 4 6 +
      segHi 3 5 6 10 + segHi 5 9 10 18
    r_lo ^ 2 - r_hi ^ 18 / 9 + (e_lo ^ 2 - c - 1) * E_lo +
        (r_lo ^ 16 - r_hi ^ 18) / (c * 10) ≤ gmLimIntegral c ∧
      gmLimIntegral c ≤
        r_hi ^ 2 - r_lo ^ 18 / 9 + (e_hi ^ 2 - c - 1) * E_hi +
          (r_hi ^ 16 - r_lo ^ 18) / (c * 9) + r_hi ^ 18 / 90 := by
  intro r_lo r_hi segLo segHi E_lo E_hi
  have he_hi_pos : 0 < e_hi := lt_of_lt_of_le he0 (he_lo.trans he_hi)
  have hr_lo_pos : 0 < r_lo := by positivity
  have hr_bounds : r_lo ≤ Real.exp (-(c / 2)) ∧ Real.exp (-(c / 2)) ≤ r_hi := by
    rw [Real.exp_neg, ← one_div]
    exact ⟨one_div_le_one_div_of_le (Real.exp_pos _) he_hi, one_div_le_one_div_of_le he0 he_lo⟩
  have hpow_bounds (k : ℕ) :
      r_lo ^ k ≤ Real.exp (-c * ((k : ℝ) / 2)) ∧ Real.exp (-c * ((k : ℝ) / 2)) ≤ r_hi ^ k := by
    rw [show Real.exp (-c * ((k : ℝ) / 2)) = (Real.exp (-(c / 2))) ^ k by
      rw [← Real.exp_natCast_mul]; congr 1; ring]
    exact ⟨pow_le_pow_left₀ hr_lo_pos.le hr_bounds.1 k,
      pow_le_pow_left₀ (Real.exp_pos _).le hr_bounds.2 k⟩
  have hec_bounds : e_lo ^ 2 ≤ Real.exp c ∧ Real.exp c ≤ e_hi ^ 2 := by
    rw [show Real.exp c = Real.exp (c / 2) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring]
    exact ⟨pow_le_pow_left₀ he0.le he_lo 2, pow_le_pow_left₀ (Real.exp_pos _).le he_hi 2⟩
  have hseg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ka kb : ℕ}
      (hka : a = (ka : ℝ) / 2) (hkb : b = (kb : ℝ) / 2) :
      segLo a b ka kb ≤ ∫ w in a..b, Real.exp (-c * w) / w ∧
        ∫ w in a..b, Real.exp (-c * w) / w ≤ segHi a b ka kb := by
    have h1 := expInt_subinterval_bounds hc ha hab
    have hea := hka ▸ hpow_bounds ka
    have heb := hkb ▸ hpow_bounds kb
    have ha_b := mul_bracket_eval (q := invTaylorAnti c ((a + b) / 2) a) hea
    have hb_b := mul_bracket_eval (q := invTaylorAnti c ((a + b) / 2) b) heb
    have herr_le : ((b - a) / 2) ^ 4 / (a * ((a + b) / 2) ^ 4) *
          ((Real.exp (-c * a) - Real.exp (-c * b)) / c) ≤
        ((b - a) / 2) ^ 4 / (a * ((a + b) / 2) ^ 4) * ((r_hi ^ ka - r_lo ^ kb) / c) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith [hea.2, heb.1]) hc.le) (by positivity)
    exact ⟨by simp only [segLo]; linarith [h1.1, ha_b.1, hb_b.2],
      by simp only [segHi]; linarith [h1.2, ha_b.2, hb_b.1, herr_le]⟩
  have hsplit_E : ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w =
      (∫ w in (1 : ℝ)..(3 / 2), Real.exp (-c * w) / w) +
      (∫ w in (3 / 2 : ℝ)..2, Real.exp (-c * w) / w) +
      (∫ w in (2 : ℝ)..3, Real.exp (-c * w) / w) +
      (∫ w in (3 : ℝ)..5, Real.exp (-c * w) / w) +
      (∫ w in (5 : ℝ)..9, Real.exp (-c * w) / w) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_exp_div (c := c) (a := 1) (b := 3 / 2) zero_lt_one (by norm_num))
        (intervalIntegrable_exp_div (c := c) (a := 3 / 2) (b := 2) (by norm_num) (by norm_num)),
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_exp_div (c := c) (a := 1) (b := 2) zero_lt_one (by norm_num))
        (intervalIntegrable_exp_div (c := c) (a := 2) (b := 3) (by norm_num) (by norm_num)),
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_exp_div (c := c) (a := 1) (b := 3) zero_lt_one (by norm_num))
        (intervalIntegrable_exp_div (c := c) (a := 3) (b := 5) (by norm_num) (by norm_num)),
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_exp_div (c := c) (a := 1) (b := 5) zero_lt_one (by norm_num))
        (intervalIntegrable_exp_div (c := c) (a := 5) (b := 9) (by norm_num) (by norm_num))]
  have hs1 := hseg (a := 1) (b := 3 / 2) (ka := 2) (kb := 3) zero_lt_one (by norm_num)
    (by norm_num) (by norm_num)
  have hs2 := hseg (a := 3 / 2) (b := 2) (ka := 3) (kb := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hs3 := hseg (a := 2) (b := 3) (ka := 4) (kb := 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hs4 := hseg (a := 3) (b := 5) (ka := 6) (kb := 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hs5 := hseg (a := 5) (b := 9) (ka := 10) (kb := 18) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hE_bd : E_lo ≤ ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w ∧
      ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w ≤ E_hi := by
    rw [hsplit_E]; exact ⟨by simp only [E_lo]; linarith [hs1.1, hs2.1, hs3.1, hs4.1, hs5.1],
      by simp only [E_hi]; linarith [hs1.2, hs2.2, hs3.2, hs4.2, hs5.2]⟩
  have hE_nn : 0 ≤ ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ hw =>
      div_nonneg (Real.exp_pos _).le (by linarith [hw.1])
  -- Bound the tail e^c * ∫_9^{10} e^{-c w}/w dw = ∫_8^9 e^{-c u}/(1 + u) du.
  have htail_bd : (Real.exp (-c * 8) - Real.exp (-c * 9)) / (c * 10) ≤
        Real.exp c * ∫ w in (9 : ℝ)..10, Real.exp (-c * w) / w ∧
      Real.exp c * ∫ w in (9 : ℝ)..10, Real.exp (-c * w) / w ≤
        (Real.exp (-c * 8) - Real.exp (-c * 9)) / (c * 9) := by
    rw [show Real.exp c * ∫ w in (9 : ℝ)..10, Real.exp (-c * w) / w =
        ∫ u in (8 : ℝ)..9, Real.exp (-c * u) / (1 + u) by
      have h := integral_exp_div_one_add c 8 9; norm_num only at h; exact h.symm]
    have hint_exp89 : IntervalIntegrable (fun u : ℝ => Real.exp (-c * u)) volume 8 9 :=
      (by fun_prop : Continuous _).intervalIntegrable 8 9
    have hJ89 : ∫ u in (8 : ℝ)..9, Real.exp (-c * u) =
        (Real.exp (-c * 8) - Real.exp (-c * 9)) / c := by
      rw [integral_exp_mul (neg_ne_zero.mpr hc.ne')]; ring
    have hint_u1 := intervalIntegrable_exp_div_one_add (c := c) (by norm_num : (0 : ℝ) ≤ 8)
      (by norm_num : (8 : ℝ) ≤ 9)
    have hlo := intervalIntegral.integral_mono_on (by norm_num : (8 : ℝ) ≤ 9)
      (hint_exp89.div_const 10) hint_u1 fun u hu =>
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith [hu.1]) (by linarith [hu.2])
    have hhi := intervalIntegral.integral_mono_on (by norm_num : (8 : ℝ) ≤ 9) hint_u1
      (hint_exp89.div_const 9) fun u hu =>
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by linarith [hu.1])
    rw [intervalIntegral.integral_div, hJ89, div_div] at hlo hhi
    exact ⟨hlo, hhi⟩
  have he1 := hpow_bounds 2; have he8 := hpow_bounds 16; have he9 := hpow_bounds 18
  norm_num only at he1 he8 he9
  have hfin := gmLimIntegral_finite_bracket hc (by norm_num : (1 : ℝ) < 9)
  have hfeq := gmFiniteIntegral_eq hc (by norm_num : (1 : ℝ) < 9)
  norm_num only at hfin hfeq
  rw [show Real.exp (-c) = Real.exp (-c * 1) by ring_nf] at hfeq
  have hmul_lo : (e_lo ^ 2 - c - 1) * E_lo ≤
      (Real.exp c - c - 1) * ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w := by
    have hcoeff_le : e_lo ^ 2 - c - 1 ≤ Real.exp c - c - 1 := by linarith [hec_bounds.1]
    by_cases hE0 : 0 ≤ E_lo
    · exact mul_le_mul hcoeff_le hE_bd.1 hE0 (hcoeff_pos.trans hcoeff_le)
    · exact (mul_nonpos_of_nonneg_of_nonpos hcoeff_pos (le_of_not_ge hE0)).trans
        (mul_nonneg (hcoeff_pos.trans hcoeff_le) hE_nn)
  have hmul_hi : (Real.exp c - c - 1) * ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w ≤
      (e_hi ^ 2 - c - 1) * E_hi :=
    mul_le_mul (by linarith [hec_bounds.2]) hE_bd.2 hE_nn (by linarith [hec_bounds.1, hec_bounds.2])
  have htail_lo' : (r_lo ^ 16 - r_hi ^ 18) / (c * 10) ≤
      (Real.exp (-c * 8) - Real.exp (-c * 9)) / (c * 10) :=
    div_le_div_of_nonneg_right (by linarith [he8.1, he9.2]) (by positivity)
  have htail_hi' : (Real.exp (-c * 8) - Real.exp (-c * 9)) / (c * 9) ≤
      (r_hi ^ 16 - r_lo ^ 18) / (c * 9) :=
    div_le_div_of_nonneg_right (by linarith [he8.2, he9.1]) (by positivity)
  exact ⟨by linarith [hfin.1, hfeq, he1.1, he9.2, hmul_lo, htail_bd.1, htail_lo'],
    by linarith [hfin.2, hfeq, he1.2, he9.1, hmul_hi, htail_bd.2, htail_hi']⟩

private theorem exp_bounds_of_range {x lo hi : ℝ} {N : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hN : 0 < N)
    (hlo : lo ≤ ∑ m ∈ Finset.range N, x ^ m / (m.factorial : ℝ))
    (hhi : (∑ m ∈ Finset.range N, x ^ m / (m.factorial : ℝ)) +
      x ^ N * ((N + 1 : ℕ) : ℝ) / ((N.factorial : ℝ) * (N : ℝ)) ≤ hi) :
    lo ≤ Real.exp x ∧ Real.exp x ≤ hi :=
  ⟨hlo.trans (Real.sum_le_exp_of_nonneg hx0 N),
    le_trans (by simpa [Nat.cast_succ] using Real.exp_bound' hx0 hx1 hN) hhi⟩

/-- **Rigorous lower bound on the Gilbert–Mosteller constant**:
`58 / 100 < gilbertMostellerConst`. -/
theorem gilbertMostellerConst_gt_58_div_100 : (58 / 100 : ℝ) < gilbertMostellerConst := by
  have hanti : gmLimIntegral (8044 / 10000) ≤ gilbertMostellerConst := by
    have h := (gmLimIntegral_sub_le gmC_pos.le gmC_mem_Ioo.2.le (by linarith [gmC_mem_Ioo.1])).1
    unfold gilbertMostellerConst; linarith
  have hexp := exp_bounds_of_range (x := (8044 / 10000 : ℝ) / 2) (lo := 149510 / 100000)
    (hi := 149514 / 100000) (N := 6) (by norm_num) (by norm_num) (by omega)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  have hbr := (gmLimIntegral_rat_bracket (c := 8044 / 10000) (by norm_num) (by norm_num)
    hexp.1 hexp.2 (by norm_num)).1
  refine lt_of_lt_of_le ?_ (hbr.trans hanti)
  dsimp only [invTaylorAnti]; norm_num

/-- **Rigorous upper bound on the Gilbert–Mosteller constant**:
`gilbertMostellerConst < 581 / 1000`. -/
theorem gilbertMostellerConst_lt_581_div_1000 : gilbertMostellerConst < (581 / 1000 : ℝ) := by
  have hanti : gilbertMostellerConst ≤ gmLimIntegral (8043 / 10000) := by
    have h := (gmLimIntegral_sub_le (by norm_num : (0 : ℝ) ≤ 8043 / 10000) gmC_mem_Ioo.1.le
      (by linarith [gmC_mem_Ioo.2])).1
    unfold gilbertMostellerConst; linarith
  have hexp := exp_bounds_of_range (x := (8043 / 10000 : ℝ) / 2) (lo := 149502 / 100000)
    (hi := 149506 / 100000) (N := 6) (by norm_num) (by norm_num) (by omega)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  have hbr := (gmLimIntegral_rat_bracket (c := 8043 / 10000) (by norm_num) (by norm_num)
    hexp.1 hexp.2 (by norm_num)).2
  refine lt_of_le_of_lt (hanti.trans hbr) ?_
  dsimp only [invTaylorAnti]; norm_num

/-- For every `n ≥ 1`, the Gilbert–Mosteller full-information rule wins with probability strictly
exceeding `58 / 100` (and in fact at least `gilbertMostellerConst > 0.58`). -/
theorem winProb_gmThresholdRule_gt_58_div_100 {n : ℕ} (hn : 1 ≤ n) :
    (58 / 100 : ℝ) < winProb (gmThresholdRule n) n := by
  rw [winProb_gmThresholdRule]
  exact lt_of_lt_of_le gilbertMostellerConst_gt_58_div_100
    (gilbertMostellerConst_le_gmValue_zero hn)

/-- **Strict separation from the no-information secretary problem**: for every `n ≥ 2` and every
rank-based rule `rule : Secretary.Rule`, the optimal full-information rule strictly beats the
no-information success probability. -/
theorem secretary_successProb_lt_fullInfo {n : ℕ} (hn : 2 ≤ n) (rule : Secretary.Rule) :
    Secretary.successProb rule n < winProb (gmThresholdRule n) n := by
  have hfi := winProb_gmThresholdRule_gt_58_div_100 (n := n) (by omega)
  by_cases hn5 : 5 ≤ n
  · have hno := Secretary.successProb_le_exp_neg_one_add rule n
    have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 :=
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num :
        (8 / 3 : ℝ) ≤ ∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ)).trans
        (Real.sum_le_exp_of_nonneg zero_le_one 4)
    have hexp_neg : Real.exp (-1) ≤ 3 / 8 := by
      rw [Real.exp_neg, ← one_div]
      exact (one_div_le_one_div_of_le (by norm_num) hexp1).trans (by norm_num)
    have hinv : 1 / (n : ℝ) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn5)
    linarith
  · have hopt := Secretary.successProb_le_successProb_optimalCutoff rule n
    set r := Secretary.optimalCutoff n
    have hr1 : 1 ≤ r := Secretary.one_le_optimalCutoff n
    have hcut_le : Secretary.successProb (Secretary.cutoffRule r) n ≤ 1 / 2 := by
      rcases eq_or_lt_of_le hr1 with hr_eq | hr2
      · rw [← hr_eq, Secretary.successProb_cutoffRule_one]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
      · rw [Secretary.successProb_cutoffRule hr2]
        by_cases hrn : n < r
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]; norm_num
        · have hcases : (n = 2 ∧ r = 2) ∨ (n = 3 ∧ r = 2) ∨ (n = 3 ∧ r = 3) ∨
              (n = 4 ∧ r = 2) ∨ (n = 4 ∧ r = 3) ∨ (n = 4 ∧ r = 4) := by omega
          rcases hcases with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ |
              ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;>
            simp only [hr, Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 4),
              Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 3),
              Finset.sum_Icc_succ_top (by norm_num : 3 ≤ 4),
              Finset.Icc_self, Finset.sum_singleton] <;> norm_num
    linarith

end Cslib.Probability.OptimalStopping.FullInfoSecretary
