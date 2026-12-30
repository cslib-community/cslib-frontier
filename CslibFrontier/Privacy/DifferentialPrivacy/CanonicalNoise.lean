/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.GaussianDP
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Privacy.DifferentialPrivacy.Laplace
public import CslibFrontier.Probability.HypothesisTesting.CanonicalNoise
public import CslibFrontier.Probability.HypothesisTesting.Tulap
public import CslibFrontier.Probability.PMF.RealExpect
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Canonical noise distributions for `f`-differential privacy and private hypothesis testing

This module connects the pure-probability theory of **canonical noise distributions (CNDs)**
(`CslibFrontier.Probability.HypothesisTesting.CanonicalNoise` and `Tulap`) to `f`-differential
privacy (`FDP`) and formalizes the mechanism, non-CND counterexample, and private hypothesis
testing results of [AwanVadhan2023]:

* **Additive-noise CND mechanisms** (`Definition 3.1` & `Theorem 3.9`, pp. 7–9): for any CND `μ`
  of `f` and any query `q : D → ℝ` with `Sensitivity Adj q Δ`, the additive-noise mechanism
  `additiveNoiseMechanism q Δ μ x = μ.map (fun z => q x + Δ * z)` satisfies `FDP Adj _ f`
  (`fdp_additiveNoiseMechanism_of_isCND`), attains exact trade-off `f` whenever `|q x - q y| = Δ`
  and `0 < Δ` (`tradeOff_additiveNoiseMechanism_eq_of_dist_eq`), and specializes to `cndMeasure f`
  (`fdp_cndMechanism`) and `gaussianMechanism` (`gaussianMechanism_eq_additiveNoiseMechanism`).
  Property 1 of Definition 3.1 is equivalent to `f`-DP of every sensitivity-`Δ` additive-noise
  mechanism (`fdp_additiveNoiseMechanism_iff_tradeOff_shift_ge`).
* **Continuous Laplace is not a CND** (`Example 3.2`, p. 7): for every `ε > 0`,
  `laplaceMeasure 0 (1 / ε)` satisfies the shift lower bound for `approxDPTradeOff ε 0`
  (`fdp_laplaceMeasure_shift`), yet fails exact tightness at level `(1 / 2) * exp (-ε / 2)` and is
  therefore not a CND for `approxDPTradeOff ε 0` (`not_isCND_laplaceMeasure`).
* **Characterization of `f`-DP hypothesis tests** (`Lemma 4.1` & `Corollary 4.3`, p. 11): a
  randomized test `φ : D → unitInterval` satisfies `IsFDPTest Adj φ f` if and only if
  `φ x ≤ 1 - f (φ y)` on adjacent datasets (`isFDPTest_iff`), and when `φ` takes values in
  `(0, 1)` and `μ` is a CND for `f`, if and only if `F⁻¹(φ x) ≤ F⁻¹(φ y) + 1`
  (`isFDPTest_iff_cdfQuantile`).
* **Free `f`-DP p-values** (`Theorem 4.5`, p. 12): releasing `T(x) = F⁻¹(φ x) + N` (`N ~ μ`)
  satisfies `f`-DP (`fdp_cndTestStatistic`), thresholding `T ≥ 0` recovers `Bern(φ x)`
  (`map_decide_cndTestStatistic`), `cndCompositePValue μ φ H₀` yields a valid p-value for every
  `P ∈ H₀` (`cndCompositePValue_valid`), and for a simple null `P` with `∫ φ ∂P = α`, rejecting
  when `cndPValue μ φ P T ≤ α` is at least as powerful as `φ` at every alternative `Q`
  (`cndPValue_power_ge`).
* **Exchangeable symmetrization & most powerful `f`-DP tests for exchangeable binary data**
  (`Lemma 4.7` & `Theorem 4.8`, pp. 13–14): permutation averaging preserves `f`-DP and expectations
  under exchangeable distributions (`exists_exchangeable_isFDPTest`), and for exchangeable binary
  distributions `P, Q` with monotone likelihood ratio in the count of `true` entries and
  `α ∈ (0, 1)`, there exists a threshold `m` such that `φ*(x) = F(countTrue x - m)` is a most
  powerful level-`α` `f`-DP test (`exists_ump_fdp_binary_test`), coinciding with the piecewise
  recurrence form (Part 1) and the free private p-value `T = countTrue X + N` (Part 3).

## Main definitions

* `Cslib.Privacy.additiveNoiseMechanism`: additive-noise mechanism `q(x) + Δ · N`.
* `Cslib.Privacy.IsFDPTest`: `f`-DP for a randomized hypothesis test `φ : D → unitInterval`.
* `Cslib.Privacy.cndTestStatistic`, `Cslib.Privacy.cndPValue`,
  `Cslib.Privacy.cndCompositePValue`: private test statistic and free p-values from a CND.
* `Cslib.Privacy.IsExchangeable`, `Cslib.Privacy.countTrue`, `Cslib.Privacy.binSumPMF`:
  exchangeable distributions on `Fin n → X` and binary count sufficient statistic.

## References

* [AwanVadhan2023]
* [DongRothSu2022]
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators unitInterval Topology

namespace Cslib.Privacy

open Probability

/-! ### Additive-noise mechanisms from canonical noise distributions -/

section AdditiveNoise

variable {D : Type*}

/-- The univariate **additive-noise mechanism** `M(x) = q(x) + Δ · N` with `N ~ μ`
([AwanVadhan2023, Definition 3.1, p. 7]). -/
@[expose] noncomputable def additiveNoiseMechanism (q : D → ℝ) (Δ : ℝ) (μ : Measure ℝ) (x : D) :
    Measure ℝ :=
  μ.map (fun z => q x + Δ * z)

instance isProbabilityMeasure_additiveNoiseMechanism (q : D → ℝ) (Δ : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (x : D) :
    IsProbabilityMeasure (additiveNoiseMechanism q Δ μ x) := by
  refine ⟨?_⟩
  rw [additiveNoiseMechanism, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

/-- For `0 < Δ`, the trade-off function between two outputs of `additiveNoiseMechanism q Δ μ`
reduces to the standardized shift `(q y - q x) / Δ` of `μ`. -/
theorem tradeOff_additiveNoiseMechanism (q : D → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (x y : D) {α : ℝ} (hα : 0 ≤ α) :
    tradeOff (additiveNoiseMechanism q Δ μ x) (additiveNoiseMechanism q Δ μ y) α =
      tradeOff μ (μ.map (· + (q y - q x) / Δ)) α := by
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun z => q x + Δ * z
      invFun := fun w => (w - q x) / Δ
      left_inv := fun z => by
        dsimp
        field_simp [hΔ.ne']
        ring
      right_inv := fun w => by
        dsimp
        field_simp [hΔ.ne']
        ring
      measurable_toFun := by
        change Measurable fun z : ℝ => q x + Δ * z
        fun_prop
      measurable_invFun := by
        change Measurable fun w : ℝ => (w - q x) / Δ
        fun_prop }
  have hy : additiveNoiseMechanism q Δ μ y = (μ.map (· + (q y - q x) / Δ)).map e := by
    rw [additiveNoiseMechanism, Measure.map_map e.measurable (by fun_prop)]
    congr 1
    funext z
    dsimp [e]
    field_simp [hΔ.ne']
    ring
  rw [hy, additiveNoiseMechanism, show (fun z => q x + Δ * z) = (e : ℝ → ℝ) from rfl,
    tradeOff_map_equiv μ (μ.map (· + (q y - q x) / Δ)) e hα]

private theorem tradeOff_shift_neg_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ.map Neg.neg = μ) (m : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    tradeOff μ (μ.map (· + (-m))) α = tradeOff μ (μ.map (· + m)) α := by
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := (· + m)
      invFun := (· - m)
      left_inv := fun z => by ring
      right_inv := fun z => by ring
      measurable_toFun := by
        change Measurable fun z : ℝ => z + m
        fun_prop
      measurable_invFun := by
        change Measurable fun z : ℝ => z - m
        fun_prop }
  have hmap : (μ.map (· + (-m))).map e = μ := by
    rw [Measure.map_map e.measurable (by fun_prop)]
    have hid : (e : ℝ → ℝ) ∘ (· + (-m)) = id := by
      funext z
      dsimp [e]
      ring
    rw [hid, Measure.map_id]
  rw [← tradeOff_map_equiv μ (μ.map (· + (-m))) e hα, hmap,
    show (e : ℝ → ℝ) = (· + m) from rfl]
  exact (tradeOff_shift_comm_of_map_neg hneg m hα).symm

/-- If `μ` is symmetric around `0` and satisfies the shift lower bound on `[0, 1]`, it also
satisfies the shift lower bound for all shifts `m` with `|m| ≤ 1`. -/
theorem tradeOff_shift_ge_of_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ.map Neg.neg = μ) {f : ℝ → ℝ}
    (hshift : ∀ m ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeOff μ (μ.map (· + m)) α)
    {m : ℝ} (hm : |m| ≤ 1) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    f α ≤ tradeOff μ (μ.map (· + m)) α := by
  rcases le_total 0 m with hm0 | hm0
  · exact hshift m ⟨hm0, (le_abs_self m).trans hm⟩ α hα
  · rw [show m = -(-m) by ring, tradeOff_shift_neg_eq hneg (-m) hα.1]
    exact hshift (-m) ⟨by linarith, (neg_le_abs m).trans hm⟩ α hα

/-- **Additive-noise CND mechanism is `f`-DP** ([AwanVadhan2023, Definition 3.1(1), p. 7]):
for any CND `μ` of `f` and any query `q : D → ℝ` with `Sensitivity Adj q Δ`,
`additiveNoiseMechanism q Δ μ` satisfies `FDP Adj _ f`. -/
theorem fdp_additiveNoiseMechanism_of_isCND {Adj : D → D → Prop} {q : D → ℝ} {Δ : ℝ}
    (hq : Sensitivity Adj q Δ) {μ : Measure ℝ} {f : ℝ → ℝ} (hμ : IsCND μ f) :
    FDP Adj (additiveNoiseMechanism q Δ μ) f := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  intro x y hxy α hα
  rcases lt_trichotomy Δ 0 with hΔ | rfl | hΔ
  · exact absurd (hq hxy) (not_le_of_gt (hΔ.trans_le (abs_nonneg _)))
  · have hqeq : q x = q y := sub_eq_zero.mp (abs_nonpos_iff.mp (hq hxy))
    rw [additiveNoiseMechanism, additiveNoiseMechanism, hqeq, tradeOff_self _ hα]
    have h0 := hμ.tradeOff_shift_ge 0 ⟨le_rfl, zero_le_one⟩ α hα
    have hmap0 : μ.map (· + (0 : ℝ)) = μ := by simp
    rwa [hmap0, tradeOff_self μ hα] at h0
  · rw [tradeOff_additiveNoiseMechanism q hΔ μ x y hα.1]
    have hm : |(q y - q x) / Δ| ≤ 1 := by
      rw [abs_div, abs_of_pos hΔ, div_le_one hΔ, abs_sub_comm]
      exact hq hxy
    exact tradeOff_shift_ge_of_abs_le hμ.map_neg_eq hμ.tradeOff_shift_ge hm hα

/-- **Exact tightness of an additive-noise CND mechanism** ([AwanVadhan2023, Definition 3.1(2),
p. 7]): when `0 < Δ` and `|q x - q y| = Δ`, the trade-off between outputs of
`additiveNoiseMechanism q Δ μ` equals `f` on `(0, 1)`. -/
theorem tradeOff_additiveNoiseMechanism_eq_of_dist_eq {q : D → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    {μ : Measure ℝ} {f : ℝ → ℝ} (hμ : IsCND μ f) {x y : D} (hxy : |q x - q y| = Δ)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    tradeOff (additiveNoiseMechanism q Δ μ x) (additiveNoiseMechanism q Δ μ y) α = f α := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [tradeOff_additiveNoiseMechanism q hΔ μ x y hα.1.le]
  have habs : |(q y - q x) / Δ| = 1 := by
    rw [abs_div, abs_of_pos hΔ, abs_sub_comm, hxy, div_self hΔ.ne']
  rcases eq_or_eq_neg_of_abs_eq habs with h1 | hm1
  · rw [h1]
    exact hμ.tradeOff_one_eq α hα
  · rw [hm1, tradeOff_shift_neg_eq hμ.map_neg_eq 1 hα.1.le]
    exact hμ.tradeOff_one_eq α hα

/-- **Equivalence with Definition 3.1(1)** ([AwanVadhan2023, p. 7]): for a zero-symmetric
probability measure `μ`, the shift condition `T(μ, μ + m) ≥ f` for all `m ∈ [0, 1]` holds if and
only if `additiveNoiseMechanism q Δ μ` is `f`-DP for every sensitivity-`Δ` real query with `Δ > 0`.
-/
theorem fdp_additiveNoiseMechanism_iff_tradeOff_shift_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ.map Neg.neg = μ) (f : ℝ → ℝ) :
    (∀ m ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeOff μ (μ.map (· + m)) α) ↔
      ∀ (Adj : ℝ → ℝ → Prop) (q : ℝ → ℝ) (Δ : ℝ), 0 < Δ → Sensitivity Adj q Δ →
        FDP Adj (additiveNoiseMechanism q Δ μ) f := by
  constructor
  · intro hshift Adj q Δ hΔ hq x y hxy α hα
    rw [tradeOff_additiveNoiseMechanism q hΔ μ x y hα.1]
    have hm : |(q y - q x) / Δ| ≤ 1 := by
      rw [abs_div, abs_of_pos hΔ, div_le_one hΔ, abs_sub_comm]
      exact hq hxy
    exact tradeOff_shift_ge_of_abs_le hneg hshift hm hα
  · intro hfdp m hm α hα
    have hq : Sensitivity (fun x y : ℝ => |x - y| ≤ 1) id 1 := fun _ _ hxy => hxy
    have hstep := hfdp (fun x y : ℝ => |x - y| ≤ 1) id 1 one_pos hq
      (show |(0 : ℝ) - m| ≤ 1 by simpa [abs_of_nonneg hm.1] using hm.2) α hα
    rw [tradeOff_additiveNoiseMechanism id one_pos μ 0 m hα.1, id_eq, id_eq, sub_zero, div_one]
      at hstep
    exact hstep

/-- **Universal `f`-DP mechanism via the constructed CND** ([AwanVadhan2023, Theorem 3.9, p. 9]):
for any nontrivial symmetric trade-off function `f` and sensitivity-`Δ` query `q`,
`additiveNoiseMechanism q Δ (cndMeasure f)` satisfies `FDP Adj _ f`. -/
theorem fdp_cndMechanism {Adj : D → D → Prop} {q : D → ℝ} {Δ : ℝ}
    (hq : Sensitivity Adj q Δ) {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    (hnt : IsNontrivialTradeOff f) :
    FDP Adj (additiveNoiseMechanism q Δ (cndMeasure f)) f :=
  fdp_additiveNoiseMechanism_of_isCND hq (isCND_cndMeasure hf hnt)

/-- The calibrated Gaussian mechanism `gaussianMechanism q (Δ / μ)` coincides pointwise with
`additiveNoiseMechanism q Δ (gaussianReal 0 ((1 / μ) ^ 2).toNNReal)` for all `Δ, μ : ℝ`. -/
theorem gaussianMechanism_eq_additiveNoiseMechanism (q : D → ℝ) (Δ μ : ℝ) (x : D) :
    gaussianMechanism q (Δ / μ) x =
      additiveNoiseMechanism q Δ (gaussianReal 0 ((1 / μ) ^ 2).toNNReal) x := by
  have hcomp : (fun z => q x + Δ * z) = (fun w => w + q x) ∘ (fun z => Δ * z) := by
    funext z
    dsimp
    ring
  rw [gaussianMechanism, additiveNoiseMechanism, hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const, mul_zero, zero_add]
  congr 1
  ext
  simp only [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_mul]
  change (Δ / μ) ^ 2 = Δ ^ 2 * (1 / μ) ^ 2
  ring

end AdditiveNoise

/-! ### Continuous Laplace is not a canonical noise distribution (`Example 3.2`) -/

section LaplaceNotCND

/-- For every `ε > 0`, `laplaceMeasure 0 (1 / ε)` satisfies the shift lower bound (Property 1 of
Definition 3.1) for `approxDPTradeOff ε 0` ([AwanVadhan2023, Example 3.2, p. 7]). -/
theorem fdp_laplaceMeasure_shift {ε : ℝ} (hε : 0 < ε) :
    ∀ m ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) 1,
      approxDPTradeOff ε 0 α ≤
        tradeOff (laplaceMeasure 0 (1 / ε)) ((laplaceMeasure 0 (1 / ε)).map (· + m)) α := by
  intro m hm
  rw [← laplaceMeasure_eq_map_add m (1 / ε), ← approxClose_iff_tradeOff_ge]
  intro A _
  have h1 : |0 - m| ≤ 1 := by
    rw [zero_sub, abs_neg, abs_of_nonneg hm.1]
    exact hm.2
  have h2 : |m - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg hm.1]
    exact hm.2
  have hratio : 1 / (1 / ε) = ε := by field_simp [hε.ne']
  have hle1 := laplaceMeasure_apply_le (div_pos one_pos hε) h1 A
  have hle2 := laplaceMeasure_apply_le (div_pos one_pos hε) h2 A
  rw [hratio] at hle1 hle2
  have toReal_le : ∀ {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      P A ≤ ENNReal.ofReal (Real.exp ε) * Q A → P.real A ≤ Real.exp ε * Q.real A + 0 := by
    intro P Q _ _ hPQ
    rw [add_zero, measureReal_def, measureReal_def]
    have hfin : ENNReal.ofReal (Real.exp ε) * Q A ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q A)
    calc (P A).toReal ≤ (ENNReal.ofReal (Real.exp ε) * Q A).toReal :=
          ENNReal.toReal_mono hfin hPQ
      _ = Real.exp ε * (Q A).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le]
  exact ⟨toReal_le hle1, toReal_le hle2⟩

private theorem laplaceMeasure_map_neg {ε : ℝ} (hε : 0 < ε) :
    (laplaceMeasure 0 (1 / ε)).map Neg.neg = laplaceMeasure 0 (1 / ε) := by
  have hσ : 0 < 1 / ε := div_pos one_pos hε
  rw [laplaceMeasure_of_pos 0 hσ]
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (hs.preimage measurable_neg),
    withDensity_apply _ hs]
  conv_lhs =>
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), measurableEmbedding_neg.restrict_map,
      lintegral_map (measurable_laplacePDF 0 (1 / ε)) measurable_neg]
  have hpre : Neg.neg ⁻¹' (Neg.neg ⁻¹' s) = s := by
    ext x
    simp
  rw [hpre]
  refine setLIntegral_congr_fun hs fun x _ => ?_
  rw [laplacePDF_of_pos 0 hσ, laplacePDF_of_pos 0 hσ, sub_zero, sub_zero, abs_neg]

private theorem laplaceMeasure_real_Ioi {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    (laplaceMeasure 0 (1 / ε)).real (Ioi t) = (1 / 2) * Real.exp (-(ε * t)) := by
  have hgt : {x : ℝ | t < |x - 0|} = Iio (-t) ∪ Ioi t := by
    ext x
    simp [lt_abs, lt_neg, or_comm]
  have hdisj : Disjoint (Iio (-t)) (Ioi t) :=
    Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ => by
      simp only [mem_Iio, mem_Ioi] at h1 h2
      linarith
  have heq_neg : laplaceMeasure 0 (1 / ε) (Iio (-t)) = laplaceMeasure 0 (1 / ε) (Ioi t) := by
    conv_lhs => rw [← laplaceMeasure_map_neg hε]
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1
    ext x
    simp
  have htot := laplaceMeasure_abs_sub_gt 0 (div_pos one_pos hε) ht
  rw [hgt, measure_union hdisj measurableSet_Ioi, heq_neg, ← two_mul] at htot
  have hreal := congrArg ENNReal.toReal htot
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    at hreal
  rw [measureReal_def, show -(ε * t) = -t / (1 / ε) by field_simp [hε.ne']]
  linarith

private theorem laplaceMeasure_one_real_Ioi_half {ε : ℝ} (hε : 0 < ε) :
    (laplaceMeasure 1 (1 / ε)).real (Ioi (1 / 2 : ℝ)) = 1 - (1 / 2) * Real.exp (-ε / 2) := by
  have hσ : 0 < 1 / ε := div_pos one_pos hε
  rw [laplaceMeasure_eq_map_add 1 (1 / ε), map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  have hpre : (· + (1 : ℝ)) ⁻¹' Ioi (1 / 2) = (Iic (-1 / 2 : ℝ))ᶜ := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_compl_iff, mem_Iic]
    constructor <;> intro h <;> linarith
  have hnoatom : (laplaceMeasure 0 (1 / ε)).real {-1 / 2} = 0 := by
    rw [laplaceMeasure_of_pos 0 hσ, measureReal_def,
      withDensity_apply _ (measurableSet_singleton _)]
    simp
  have hIio : (laplaceMeasure 0 (1 / ε)).real (Iic (-1 / 2 : ℝ)) =
      (laplaceMeasure 0 (1 / ε)).real (Iio (-1 / 2 : ℝ)) := by
    have hun : Iic (-1 / 2 : ℝ) = Iio (-1 / 2 : ℝ) ∪ {-1 / 2} := Iio_union_right.symm
    rw [hun, measureReal_union (Set.disjoint_singleton_right.mpr (by simp))
      (measurableSet_singleton _), hnoatom, add_zero]
  have hneg : (laplaceMeasure 0 (1 / ε)).real (Iio (-1 / 2 : ℝ)) =
      (laplaceMeasure 0 (1 / ε)).real (Ioi (1 / 2 : ℝ)) := by
    conv_lhs => rw [← laplaceMeasure_map_neg hε]
    rw [map_measureReal_apply measurable_neg measurableSet_Iio]
    congr 1
    ext x
    simp only [mem_preimage, mem_Iio, mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [hpre, measureReal_compl measurableSet_Iic, probReal_univ, hIio, hneg,
    laplaceMeasure_real_Ioi hε (by norm_num)]
  ring_nf

private theorem laplacePDFReal_cmp_half {ε x : ℝ} (hε : 0 < ε) :
    (1 * laplacePDFReal 0 (1 / ε) x < laplacePDFReal 1 (1 / ε) x → 1 / 2 < x) ∧
      (laplacePDFReal 1 (1 / ε) x < 1 * laplacePDFReal 0 (1 / ε) x → ¬ 1 / 2 < x) := by
  have hσ : 0 < 1 / ε := div_pos one_pos hε
  refine ⟨fun hx => ?_, fun hx hgt => ?_⟩
  · rw [one_mul, laplacePDFReal_of_pos _ hσ, laplacePDFReal_of_pos _ hσ,
      mul_lt_mul_iff_right₀ (by positivity), Real.exp_lt_exp,
      div_lt_div_iff_of_pos_right hσ, neg_lt_neg_iff, sub_zero] at hx
    rcases lt_or_ge x 0 with h0 | h0
    · rw [abs_of_neg h0, abs_of_neg (by linarith)] at hx
      linarith
    · rcases lt_or_ge x 1 with h1 | h1
      · rw [abs_of_nonneg h0, abs_of_neg (by linarith)] at hx
        linarith
      · linarith
  · rw [one_mul, laplacePDFReal_of_pos _ hσ, laplacePDFReal_of_pos _ hσ,
      mul_lt_mul_iff_right₀ (by positivity), Real.exp_lt_exp,
      div_lt_div_iff_of_pos_right hσ, neg_lt_neg_iff, sub_zero] at hx
    rcases lt_or_ge x 1 with h1 | h1
    · rw [abs_of_pos (by linarith), abs_of_neg (by linarith)] at hx
      linarith
    · rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at hx
      linarith

private theorem tradeOff_laplaceMeasure_one_mid {ε : ℝ} (hε : 0 < ε) :
    tradeOff (laplaceMeasure 0 (1 / ε)) (laplaceMeasure 1 (1 / ε))
      ((1 / 2) * Real.exp (-ε / 2)) = (1 / 2) * Real.exp (-ε / 2) := by
  have hσ : 0 < 1 / ε := div_pos one_pos hε
  let ψ : ℝ → ℝ := Set.indicator (Ioi (1 / 2 : ℝ)) 1
  have hψm : Measurable ψ := measurable_const.indicator measurableSet_Ioi
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hψ1 : ∀ x, ψ x ≤ 1 := fun x => by
    simp only [ψ]
    by_cases hx : x ∈ Ioi (1 / 2 : ℝ)
    · rw [Set.indicator_of_mem hx]
      exact le_rfl
    · rw [Set.indicator_of_notMem hx]
      exact zero_le_one
  have hdens : ∀ μ : ℝ, laplaceMeasure μ (1 / ε) =
      volume.withDensity (fun x => ENNReal.ofReal (laplacePDFReal μ (1 / ε) x)) := fun μ => by
    rw [laplaceMeasure_of_pos μ hσ]
    congr 1
    exact funext (laplacePDF_eq_ofReal μ (1 / ε))
  have hnp := tradeOff_eq_of_neymanPearson (ν := volume)
    (P := laplaceMeasure 0 (1 / ε)) (Q := laplaceMeasure 1 (1 / ε))
    (measurable_laplacePDFReal 0 (1 / ε)) (measurable_laplacePDFReal 1 (1 / ε))
    (laplacePDFReal_nonneg 0 (1 / ε)) (laplacePDFReal_nonneg 1 (1 / ε))
    (hdens 0) (hdens 1) zero_le_one hψm hψ0 hψ1
    (fun x hx => Set.indicator_of_mem ((laplacePDFReal_cmp_half hε).1 hx) 1)
    (fun x hx => Set.indicator_of_notMem ((laplacePDFReal_cmp_half hε).2 hx) 1)
  have hP : ∫ x, ψ x ∂laplaceMeasure 0 (1 / ε) = (1 / 2) * Real.exp (-ε / 2) := by
    rw [integral_indicator_one measurableSet_Ioi, laplaceMeasure_real_Ioi hε (by norm_num)]
    ring_nf
  have hQ : ∫ x, ψ x ∂laplaceMeasure 1 (1 / ε) = 1 - (1 / 2) * Real.exp (-ε / 2) := by
    rw [integral_indicator_one measurableSet_Ioi, laplaceMeasure_one_real_Ioi_half hε]
  rw [hP, hQ] at hnp
  linarith

/-- **Continuous Laplace is not a CND for `(ε, 0)`-DP** ([AwanVadhan2023, Example 3.2, p. 7]):
for every `ε > 0`, `laplaceMeasure 0 (1 / ε)` is not a canonical noise distribution for
`approxDPTradeOff ε 0`. -/
theorem not_isCND_laplaceMeasure {ε : ℝ} (hε : 0 < ε) :
    ¬ IsCND (laplaceMeasure 0 (1 / ε)) (approxDPTradeOff ε 0) := by
  intro hCND
  set α := (1 / 2 : ℝ) * Real.exp (-ε / 2)
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := by
    have : Real.exp (-ε / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp [α]
    linarith
  have h1 := hCND.tradeOff_one_eq α ⟨hα_pos, hα_lt1⟩
  rw [← laplaceMeasure_eq_map_add 1 (1 / ε), tradeOff_laplaceMeasure_one_mid hε] at h1
  have hlt : approxDPTradeOff ε 0 α < α := by
    rw [approxDPTradeOff]
    refine max_lt hα_pos (max_lt ?_ ?_)
    · have hexp : Real.exp ε * Real.exp (-ε / 2) = Real.exp (ε / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hsq : 0 < (Real.exp (ε / 4) - Real.exp (-ε / 4)) ^ 2 := by
        apply sq_pos_of_ne_zero
        intro h0
        have := Real.exp_injective (sub_eq_zero.mp h0)
        linarith
      have h1' : Real.exp (ε / 4) ^ 2 = Real.exp (ε / 2) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      have h2' : Real.exp (-ε / 4) ^ 2 = Real.exp (-ε / 2) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      have h3' : Real.exp (ε / 4) * Real.exp (-ε / 4) = 1 := by
        rw [← Real.exp_add, show ε / 4 + -ε / 4 = 0 by ring, Real.exp_zero]
      have hmul : Real.exp ε * α = (1 / 2) * Real.exp (ε / 2) := by
        dsimp [α]
        linarith [hexp]
      have hα_def : α = 1 / 2 * Real.exp (-ε / 2) := rfl
      nlinarith
    · have hprod : Real.exp (-ε) = Real.exp (-ε / 2) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      have hsq : 0 < (1 - Real.exp (-ε / 2)) ^ 2 := by
        apply sq_pos_of_ne_zero
        have : Real.exp (-ε / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      have hpos_e : 0 < Real.exp (-ε / 2) := Real.exp_pos _
      have hmul : Real.exp (-ε) * (1 - 0 - α) =
          (1 / 2) * Real.exp (-ε / 2) ^ 2 * (2 - Real.exp (-ε / 2)) := by
        dsimp [α]
        rw [hprod]
        ring
      have hα_def : α = 1 / 2 * Real.exp (-ε / 2) := rfl
      nlinarith
  have hα_def : α = 1 / 2 * Real.exp (-ε / 2) := rfl
  linarith

end LaplaceNotCND

/-! ### Private hypothesis testing (`Lemma 4.1`, `Corollary 4.3`, `Theorem 4.5`) -/

section PrivateHypothesisTests

variable {D : Type*}

/-- A randomized hypothesis test `φ : D → unitInterval` (rejecting with probability `φ x`)
satisfies **`f`-differential privacy** when the binary release mechanism `x ↦ Bern(φ x)` satisfies
`FDP Adj _ f` ([AwanVadhan2023, §4, p. 11]). -/
@[expose] def IsFDPTest (Adj : D → D → Prop) (φ : D → I) (f : ℝ → ℝ) : Prop :=
  FDP Adj (fun x => bernoulliMeasure true false (φ x)) f

private theorem convexOn_three_point {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hab : a ≤ b) (hb1 : b ≤ 1) :
    f ((1 - b) * 0 + (b - a) * x + a * 1) ≤ (1 - b) * f 0 + (b - a) * f x + a * f 1 := by
  rcases eq_or_lt_of_le (sub_nonneg.mpr hb1) with h1b | h1b
  · have hb_eq : b = 1 := by linarith
    subst hb_eq
    have hstep := hconv.2 hx ⟨zero_le_one, le_rfl⟩ (by linarith : 0 ≤ 1 - a) ha0 (by ring)
    simpa [smul_eq_mul] using hstep
  · have hst : 0 < 1 - a := by linarith
    have h1 := hconv.2 ⟨le_rfl, zero_le_one⟩ hx
      (div_nonneg (by linarith : 0 ≤ 1 - b) hst.le)
      (div_nonneg (by linarith : 0 ≤ b - a) hst.le)
      (by
        field_simp [hst.ne']
        ring)
    have hmid_mem : (1 - b) / (1 - a) * 0 + (b - a) / (1 - a) * x ∈ Icc (0 : ℝ) 1 := by
      refine ⟨add_nonneg (by norm_num) (mul_nonneg (div_nonneg (by linarith) hst.le) hx.1), ?_⟩
      have hle1 : (b - a) / (1 - a) ≤ 1 := (div_le_one hst).mpr (by linarith)
      nlinarith [hx.1, hx.2]
    have h2 := hconv.2 hmid_mem ⟨zero_le_one, le_rfl⟩ hst.le ha0 (by ring)
    have heq : (1 - a) * ((1 - b) / (1 - a) * 0 + (b - a) / (1 - a) * x) + a * 1 =
        (1 - b) * 0 + (b - a) * x + a * 1 := by field_simp [hst.ne']
    simp only [smul_eq_mul] at h1 h2
    rw [heq] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hst.le
    have hrhs : (1 - a) * ((1 - b) / (1 - a) * f 0 + (b - a) / (1 - a) * f x) =
        (1 - b) * f 0 + (b - a) * f x := by field_simp [hst.ne']
    linarith

/-- **Characterization of `f`-DP tests** ([AwanVadhan2023, Lemma 4.1, p. 11 & App. F, pp. 13–14]):
for symmetric adjacency and a symmetric trade-off function `f`, a test `φ : D → unitInterval`
satisfies `f`-DP if and only if `φ x ≤ 1 - f (φ y)` for all adjacent `x, y`. -/
theorem isFDPTest_iff {Adj : D → D → Prop} (hsym : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {φ : D → I} {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) :
    IsFDPTest Adj φ f ↔ ∀ ⦃x y⦄, Adj x y → (φ x : ℝ) ≤ 1 - f (φ y) := by
  constructor
  · intro h x y hxy
    let ψ : Bool → ℝ := fun b => if b then 1 else 0
    have hψm : Measurable ψ := by fun_prop
    have hψ0 : ∀ b, 0 ≤ ψ b := fun b => by cases b <;> simp [ψ]
    have hψ1 : ∀ b, ψ b ≤ 1 := fun b => by cases b <;> simp [ψ]
    have hint : ∀ p : I, ∫ b, ψ b ∂bernoulliMeasure true false p = (p : ℝ) := fun p => by
      rw [integral_bernoulliMeasure]
      simp [ψ]
    have hle := tradeOff_le_of_test (bernoulliMeasure true false (φ y))
      (bernoulliMeasure true false (φ x)) hψm hψ0 hψ1 (hint (φ y)).le
    rw [hint (φ x)] at hle
    have hfdp := h (hsym hxy) (φ y : ℝ) (φ y).property
    linarith
  · intro h x y hxy α hα
    rw [le_tradeOff_iff _ _ hα.1]
    intro ψ _ hψ0 hψ1 hP
    rw [integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul] at hP ⊢
    set p : ℝ := (φ x : ℝ)
    set q : ℝ := (φ y : ℝ)
    set u : ℝ := ψ true
    set v : ℝ := ψ false
    have hp : p ∈ Icc (0 : ℝ) 1 := (φ x).property
    have hq : q ∈ Icc (0 : ℝ) 1 := (φ y).property
    have h1mp : 1 - p ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have hf0 : f 0 ≤ 1 := (hf.1.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2.trans_eq (sub_zero 1)
    have hf1 : f 1 = 0 := hf.1.apply_one
    have hfp : f p ≤ 1 - q := by linarith [h (hsym hxy)]
    have hf1mp : f (1 - p) ≤ q := by
      rw [← hf.2 (1 - p) h1mp]
      exact (tradeOffInv_le_iff hf.1 h1mp hq).mpr (by linarith [h hxy])
    have hα'_mem : p * u + (1 - p) * v ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hp.1, hp.2, hψ0 true, hψ0 false],
        by nlinarith [hp.1, hp.2, hψ1 true, hψ1 false]⟩
    have hanti : f α ≤ f (p * u + (1 - p) * v) := hf.1.2.2.1 hα'_mem hα hP
    have hconv : f (p * u + (1 - p) * v) ≤ 1 - (q * u + (1 - q) * v) := by
      rcases le_total v u with hvu | huv
      · have h3 := convexOn_three_point hf.1.1 hp (hψ0 false) (hψ0 true) hvu (hψ1 true)
        have harg : (1 - u) * 0 + (u - v) * p + v * 1 = p * u + (1 - p) * v := by ring
        rw [harg, hf1] at h3
        nlinarith [hψ1 true, hvu]
      · have h3 := convexOn_three_point hf.1.1 h1mp (hψ0 true) (hψ0 false) huv (hψ1 false)
        have harg : (1 - v) * 0 + (v - u) * (1 - p) + u * 1 = p * u + (1 - p) * v := by ring
        rw [harg, hf1] at h3
        nlinarith [hψ1 false, huv]
    exact hanti.trans hconv

/-- **Quantile characterization of `f`-DP tests** ([AwanVadhan2023, Corollary 4.3, p. 11 &
App. F, p. 14]): for symmetric adjacency, a symmetric trade-off function `f`, a CND `μ` of `f`,
and an interior-valued test `φ : D → (0, 1)`, `φ` is `f`-DP if and only if
`F⁻¹(φ x) ≤ F⁻¹(φ y) + 1` for all adjacent `x, y`. -/
theorem isFDPTest_iff_cdfQuantile {Adj : D → D → Prop} (hsym : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {φ : D → I} (hφ : ∀ x, (φ x : ℝ) ∈ Ioo 0 1) {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : IsSymmetricTradeOff f) (hμ : IsCND μ f) :
    IsFDPTest Adj φ f ↔
      ∀ ⦃x y⦄, Adj x y → cdfQuantile (cdf μ) (φ x) ≤ cdfQuantile (cdf μ) (φ y) + 1 := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [isFDPTest_iff hsym hf]
  refine forall₂_congr fun x y => imp_congr_right fun _ => ?_
  rw [← hμ.cdf_cdfQuantile_add_one hf.1 (hφ y)]
  exact (cdfQuantile_le_iff (monotone_cdf μ) (fun _ => hμ.continuous_cdf.continuousWithinAt)
    (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ) (hφ x) (cdfQuantile (cdf μ) (φ y) + 1)).symm

/-- The privatized test statistic `T(x) = F⁻¹(φ x) + N` (`N ~ μ`) of [AwanVadhan2023,
Theorem 4.5, p. 12]. -/
@[expose] noncomputable def cndTestStatistic (μ : Measure ℝ) (φ : D → I) (x : D) : Measure ℝ :=
  additiveNoiseMechanism (fun y => cdfQuantile (cdf μ) (φ y)) 1 μ x

/-- **Theorem 4.5(1)** ([AwanVadhan2023, p. 12]): releasing `T(x) = F⁻¹(φ x) + N` satisfies
`f`-DP. -/
theorem fdp_cndTestStatistic {Adj : D → D → Prop} (hsym : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {φ : D → I} (hφ : ∀ x, (φ x : ℝ) ∈ Ioo 0 1) {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : IsSymmetricTradeOff f) (hμ : IsCND μ f) (hFDP : IsFDPTest Adj φ f) :
    FDP Adj (cndTestStatistic μ φ) f := by
  have hq : Sensitivity Adj (fun x => cdfQuantile (cdf μ) (φ x)) 1 := by
    intro x y hxy
    have h1 := (isFDPTest_iff_cdfQuantile hsym hφ hf hμ).mp hFDP hxy
    have h2 := (isFDPTest_iff_cdfQuantile hsym hφ hf hμ).mp hFDP (hsym hxy)
    rw [abs_sub_le_iff]
    constructor <;> linarith
  exact fdp_additiveNoiseMechanism_of_isCND hq hμ

private theorem measureReal_add_const_Ici {μ : Measure ℝ} {f : ℝ → ℝ} (hμ : IsCND μ f)
    (a s : ℝ) :
    (μ.map (fun z => a + z)).real (Ici s) = cdf μ (a - s) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
  have hpre : (fun z => a + z) ⁻¹' Ici s = Ici (s - a) := by
    ext z
    simp only [mem_preimage, mem_Ici]
    constructor <;> intro h <;> linarith
  rw [hpre]
  conv_lhs => rw [← hμ.map_neg_eq]
  rw [map_measureReal_apply measurable_neg measurableSet_Ici]
  have hneg : Neg.neg ⁻¹' Ici (s - a) = Iic (a - s) := by
    ext z
    simp only [mem_preimage, mem_Ici, mem_Iic]
    constructor <;> intro h <;> linarith
  rw [hneg, cdf_eq_real]

private theorem measurable_decide_ge (m : ℝ) : Measurable (fun t : ℝ => decide (m ≤ t)) := by
  apply measurable_to_countable'
  intro b
  cases b
  · have hpre : (fun t : ℝ => decide (m ≤ t)) ⁻¹' {false} = Iio m := by
      ext t
      simp [not_le]
    rw [hpre]
    exact measurableSet_Iio
  · have hpre : (fun t : ℝ => decide (m ≤ t)) ⁻¹' {true} = Ici m := by
      ext t
      simp
    rw [hpre]
    exact measurableSet_Ici

private theorem map_decide_ge_eq_bernoulliMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (m : ℝ) (p : I) (htrue : ν.real (Ici m) = (p : ℝ)) :
    ν.map (fun t : ℝ => decide (m ≤ t)) = bernoulliMeasure true false p := by
  have hmeas := measurable_decide_ge m
  have : IsProbabilityMeasure (ν.map (fun t : ℝ => decide (m ≤ t))) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have h1 : (ν.map (fun t : ℝ => decide (m ≤ t))).real {true} = (p : ℝ) := by
    rw [map_measureReal_apply hmeas (measurableSet_singleton true)]
    have hpre : (fun t : ℝ => decide (m ≤ t)) ⁻¹' {true} = Ici m := by
      ext t
      simp
    rw [hpre, htrue]
  refine eq_bernoulliMeasure ?_ ?_ ?_ ?_
  · intro s _ ht hf'
    have huniv : s = univ := by
      ext b
      cases b <;> simp [ht, hf']
    rw [huniv, measure_univ]
  · intro s _ ht hf'
    have hs : s = {true} := by
      ext b
      cases b <;> simp [ht, hf']
    rw [hs, ← ofReal_measureReal, h1]
    exact (ENNReal.ofReal_eq_coe_nnreal p.property.1).trans rfl
  · intro s _ ht hf'
    have hs : s = ({true} : Set Bool)ᶜ := by
      ext b
      cases b <;> simp [ht, hf']
    rw [hs, ← ofReal_measureReal, measureReal_compl (measurableSet_singleton true),
      probReal_univ, h1]
    exact (ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.property.2)).trans rfl
  · intro s _ ht hf'
    have hs : s = ∅ := by
      ext b
      cases b <;> simp [ht, hf']
    rw [hs, measure_empty]

/-- **Theorem 4.5(2)** ([AwanVadhan2023, p. 12]): thresholding `T(x) = F⁻¹(φ x) + N` at `0`
yields `Bern(φ x)`. -/
theorem map_decide_cndTestStatistic {μ : Measure ℝ} {f : ℝ → ℝ} (hμ : IsCND μ f)
    {φ : D → I} (hφ : ∀ x, (φ x : ℝ) ∈ Ioo 0 1) (x : D) :
    (cndTestStatistic μ φ x).map (fun t : ℝ => decide (0 ≤ t)) =
      bernoulliMeasure true false (φ x) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  unfold cndTestStatistic
  refine map_decide_ge_eq_bernoulliMeasure 0 (φ x) ?_
  have hfun : (fun z => cdfQuantile (cdf μ) (φ x) + 1 * z) =
      fun z => cdfQuantile (cdf μ) (φ x) + z := by
    funext z
    ring
  rw [additiveNoiseMechanism, hfun, measureReal_add_const_Ici hμ, sub_zero]
  exact cdf_cdfQuantile (monotone_cdf μ) hμ.continuous_cdf
    (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ) (hφ x)

/-- The simple-null p-value `p_P(t) = ∫ x, F(F⁻¹(φ x) - t) ∂P` of [AwanVadhan2023, Theorem 4.5(3),
p. 12]. -/
@[expose] noncomputable def cndPValue [MeasurableSpace D] (μ : Measure ℝ) (φ : D → I)
    (P : Measure D) (t : ℝ) : ℝ :=
  ∫ x, cdf μ (cdfQuantile (cdf μ) (φ x) - t) ∂P

/-- The composite-null p-value `p_{H₀}(t) = sup_{P ∈ H₀} p_P(t)` of [AwanVadhan2023,
Theorem 4.5(3), p. 12]. -/
@[expose] noncomputable def cndCompositePValue [MeasurableSpace D] (μ : Measure ℝ) (φ : D → I)
    (H₀ : Set (Measure D)) (t : ℝ) : ℝ :=
  sSup ((fun P => cndPValue μ φ P t) '' H₀)

private theorem measurable_cdfQuantile_comp [MeasurableSpace D] {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : IsCND μ f) {φ : D → I} (hφ : ∀ x, (φ x : ℝ) ∈ Ioo 0 1)
    (hφm : Measurable (fun x => (φ x : ℝ))) :
    Measurable (fun x => cdfQuantile (cdf μ) (φ x)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine measurable_of_Iic fun t => ?_
  have hpre : (fun x => cdfQuantile (cdf μ) (φ x)) ⁻¹' Iic t =
      (fun x => (φ x : ℝ)) ⁻¹' Iic (cdf μ t) := by
    ext x
    exact cdfQuantile_le_iff (monotone_cdf μ) (fun _ => hμ.continuous_cdf.continuousWithinAt)
      (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ) (hφ x) t
  rw [hpre]
  exact hφm measurableSet_Iic

private theorem marginal_Ici_eq_integral [MeasurableSpace D] {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : IsCND μ f) (P : Measure D) {g : D → ℝ} (hg : Measurable g) (s : ℝ) :
    ((P.prod μ).map (fun p : D × ℝ => g p.1 + p.2)).real (Ici s) =
      ∫ x, cdf μ (g x - s) ∂P := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hmap_m : Measurable (fun p : D × ℝ => g p.1 + p.2) :=
    (hg.comp measurable_fst).add measurable_snd
  rw [map_measureReal_apply hmap_m measurableSet_Ici, measureReal_def,
    Measure.prod_apply (hmap_m measurableSet_Ici)]
  have hsec : ∀ x : D, μ (Prod.mk x ⁻¹' ((fun p : D × ℝ => g p.1 + p.2) ⁻¹' Ici s)) =
      ENNReal.ofReal (cdf μ (g x - s)) := fun x => by
    have h1 := measureReal_add_const_Ici hμ (g x) s
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici] at h1
    rw [← ofReal_measureReal (μ := μ)]
    exact congrArg ENNReal.ofReal h1
  simp_rw [hsec]
  have hfm : Measurable (fun x => cdf μ (g x - s)) :=
    hμ.continuous_cdf.measurable.comp (hg.sub measurable_const)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => cdf_nonneg μ _)
    hfm.aestronglyMeasurable]

private theorem continuous_and_limits_integral_cdf [MeasurableSpace D] {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : IsCND μ f) (P : Measure D) [IsProbabilityMeasure P] {g : D → ℝ} (hg : Measurable g) :
    Continuous (fun t : ℝ => ∫ x, cdf μ (g x - t) ∂P) ∧
      Antitone (fun t : ℝ => ∫ x, cdf μ (g x - t) ∂P) ∧
      Tendsto (fun t : ℝ => ∫ x, cdf μ (g x - t) ∂P) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => ∫ x, cdf μ (g x - t) ∂P) atBot (𝓝 1) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hbound : ∀ t : ℝ, ∀ x : D, ‖cdf μ (g x - t)‖ ≤ (1 : ℝ) := fun t x => by
    rw [Real.norm_of_nonneg (cdf_nonneg μ _)]
    exact cdf_le_one μ _
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun x => cdf μ (g x - t)) P := fun t =>
    (hμ.continuous_cdf.measurable.comp (hg.sub measurable_const)).aestronglyMeasurable
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t₀
    exact continuousAt_of_dominated (Eventually.of_forall hmeas)
      (Eventually.of_forall fun t => Eventually.of_forall (hbound t)) (integrable_const 1)
      (Eventually.of_forall fun x =>
        (hμ.continuous_cdf.comp (continuous_const.sub continuous_id)).continuousAt)
  · intro t₁ t₂ hle
    refine integral_mono
      (Integrable.of_mem_Icc 0 1 (hmeas t₂).aemeasurable
        (Eventually.of_forall fun x => ⟨cdf_nonneg μ _, cdf_le_one μ _⟩))
      (Integrable.of_mem_Icc 0 1 (hmeas t₁).aemeasurable
        (Eventually.of_forall fun x => ⟨cdf_nonneg μ _, cdf_le_one μ _⟩))
      fun x => monotone_cdf μ (by linarith)
  · have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ : D => (1 : ℝ))
      (Eventually.of_forall hmeas)
      (Eventually.of_forall fun t => Eventually.of_forall (hbound t)) (integrable_const 1)
      (Eventually.of_forall fun x => by
        have hsub : Tendsto (fun t : ℝ => g x - t) atTop atBot := by
          simpa [sub_eq_add_neg] using
            tendsto_atBot_add_const_left atTop (g x) tendsto_neg_atTop_atBot
        exact (tendsto_cdf_atBot μ).comp hsub)
    simpa using hlim
  · have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ : D => (1 : ℝ))
      (Eventually.of_forall hmeas)
      (Eventually.of_forall fun t => Eventually.of_forall (hbound t)) (integrable_const 1)
      (Eventually.of_forall fun x => by
        have hsub : Tendsto (fun t : ℝ => g x - t) atBot atTop := by
          simpa [sub_eq_add_neg] using
            tendsto_atTop_add_const_left atBot (g x) tendsto_neg_atBot_atTop
        exact (tendsto_cdf_atTop μ).comp hsub)
    simpa using hlim

private theorem survival_sublevel_eq_Ici {G : ℝ → ℝ} (hcont : Continuous G) (hanti : Antitone G)
    (htop : Tendsto G atTop (𝓝 0)) (hbot : Tendsto G atBot (𝓝 1))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let s := sInf {t : ℝ | G t ≤ α}
    G s = α ∧ {t : ℝ | G t ≤ α} = Ici s := by
  intro s
  have hne : {t : ℝ | G t ≤ α}.Nonempty := by
    obtain ⟨t, ht⟩ := (htop.eventually (gt_mem_nhds hα.1)).exists
    exact ⟨t, ht.le⟩
  have hbdd : BddBelow {t : ℝ | G t ≤ α} := by
    obtain ⟨a, ha⟩ := (hbot.eventually (lt_mem_nhds hα.2)).exists_forall_of_atBot
    refine ⟨a, fun t ht => ?_⟩
    by_contra hlt
    exact (ha t (not_le.mp hlt).le).not_ge ht
  have hmem : s ∈ {t : ℝ | G t ≤ α} :=
    (isClosed_le hcont continuous_const).csInf_mem hne hbdd
  have hGs : G s = α := by
    refine le_antisymm hmem ?_
    by_contra hlt
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
      (α - G s) (sub_pos.mpr (not_le.mp hlt))
    have hlt_s : G (s - ε / 2) ≤ α := by
      have hdist : dist (s - ε / 2) s < ε := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith
      have hd := hball hdist
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    linarith [csInf_le hbdd hlt_s]
  refine ⟨hGs, ?_⟩
  ext t
  exact ⟨fun ht => csInf_le hbdd ht, fun ht => (hanti ht).trans_eq hGs⟩

/-- **Theorem 4.5(3), simple null exactness** ([AwanVadhan2023, p. 12]): under a simple null
`P`, the free p-value `cndPValue μ φ P` has exact type I error `α` at every level `α ∈ (0, 1)`. -/
theorem cndPValue_exact_level [MeasurableSpace D] {μ : Measure ℝ} {f : ℝ → ℝ} (hμ : IsCND μ f)
    {φ : D → I} (hφ : ∀ x, (φ x : ℝ) ∈ Ioo 0 1) (hφm : Measurable (fun x => (φ x : ℝ)))
    (P : Measure D) [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ((P.prod μ).map (fun p : D × ℝ => cdfQuantile (cdf μ) (φ p.1) + p.2)).real
      {t : ℝ | cndPValue μ φ P t ≤ α} = α := by
  have hg := measurable_cdfQuantile_comp hμ hφ hφm
  obtain ⟨hcont, hanti, htop, hbot⟩ := continuous_and_limits_integral_cdf hμ P hg
  obtain ⟨hGs, hset⟩ := survival_sublevel_eq_Ici hcont hanti htop hbot hα
  unfold cndPValue
  rw [hset, marginal_Ici_eq_integral hμ P hg, hGs]

/-- **Theorem 4.5(3), composite null validity** ([AwanVadhan2023, p. 12]): for any nonempty
family `H₀` of probability measures, `cndCompositePValue μ φ H₀` is a valid p-value for `H₀`. -/
theorem cndCompositePValue_valid [MeasurableSpace D] {μ : Measure ℝ} {f : ℝ → ℝ} (hμ : IsCND μ f)
    {φ : D → I} (hφ : ∀ x, (φ x : ℝ) ∈ Ioo 0 1) (hφm : Measurable (fun x => (φ x : ℝ)))
    {H₀ : Set (Measure D)} (hprob : ∀ P ∈ H₀, IsProbabilityMeasure P)
    {P : Measure D} (hP : P ∈ H₀) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ((P.prod μ).map (fun p : D × ℝ => cdfQuantile (cdf μ) (φ p.1) + p.2)).real
      {t : ℝ | cndCompositePValue μ φ H₀ t ≤ α} ≤ α := by
  have : IsProbabilityMeasure P := hprob P hP
  have hsub : {t : ℝ | cndCompositePValue μ φ H₀ t ≤ α} ⊆ {t : ℝ | cndPValue μ φ P t ≤ α} := by
    intro t ht
    have hbdd : BddAbove ((fun Q => cndPValue μ φ Q t) '' H₀) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      have : IsProbabilityMeasure Q := hprob Q hQ
      have hfm : Measurable (fun x => cdf μ (cdfQuantile (cdf μ) (φ x) - t)) :=
        hμ.continuous_cdf.measurable.comp
          ((measurable_cdfQuantile_comp hμ hφ hφm).sub measurable_const)
      calc cndPValue μ φ Q t ≤ ∫ _, (1 : ℝ) ∂Q :=
            integral_mono (Integrable.of_mem_Icc 0 1 hfm.aemeasurable
              (Eventually.of_forall fun x => ⟨cdf_nonneg μ _, cdf_le_one μ _⟩))
              (integrable_const 1) (fun x => cdf_le_one μ _)
        _ = 1 := by simp
    exact (le_csSup hbdd ⟨P, hP, rfl⟩).trans ht
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact (measureReal_mono hsub).trans_eq (cndPValue_exact_level hμ hφ hφm P hα)

/-- **Theorem 4.5(4)** ([AwanVadhan2023, p. 12]): for a simple null `P` with `∫ φ ∂P = α`,
rejecting when `cndPValue μ φ P T ≤ α` has power at least `∫ φ ∂Q` at every alternative `Q`. -/
theorem cndPValue_power_ge [MeasurableSpace D] {μ : Measure ℝ} {f : ℝ → ℝ} (hμ : IsCND μ f)
    {φ : D → I} (hφ : ∀ x, (φ x : ℝ) ∈ Ioo 0 1) (hφm : Measurable (fun x => (φ x : ℝ)))
    (P Q : Measure D) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα : ∫ x, (φ x : ℝ) ∂P = α) :
    ∫ x, (φ x : ℝ) ∂Q ≤
      ((Q.prod μ).map (fun p : D × ℝ => cdfQuantile (cdf μ) (φ p.1) + p.2)).real
        {t : ℝ | cndPValue μ φ P t ≤ α} := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hg := measurable_cdfQuantile_comp hμ hφ hφm
  have hanti := (continuous_and_limits_integral_cdf hμ P hg).2.1
  have hG0 : cndPValue μ φ P 0 = α := by
    rw [cndPValue, ← hα]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [sub_zero]
    exact cdf_cdfQuantile (monotone_cdf μ) hμ.continuous_cdf
      (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ) (hφ x)
  have hsub : Ici (0 : ℝ) ⊆ {t : ℝ | cndPValue μ φ P t ≤ α} :=
    fun t ht => (hanti ht).trans_eq hG0
  have hQ0 : ((Q.prod μ).map (fun p : D × ℝ => cdfQuantile (cdf μ) (φ p.1) + p.2)).real
      (Ici 0) = ∫ x, (φ x : ℝ) ∂Q := by
    rw [marginal_Ici_eq_integral hμ Q hg 0]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [sub_zero]
    exact cdf_cdfQuantile (monotone_cdf μ) hμ.continuous_cdf
      (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ) (hφ x)
  rw [← hQ0]
  exact measureReal_mono hsub

end PrivateHypothesisTests

/-! ### Exchangeable symmetrization and most powerful `f`-DP binary tests (`§4.2`) -/

section ExchangeableBinaryTests

/-- A finite distribution `P : PMF (Fin n → X)` is **exchangeable** if permuting coordinates
preserves `P` ([AwanVadhan2023, §4.2, p. 13]). -/
@[expose] def IsExchangeable {n : ℕ} {X : Type*} (P : PMF (Fin n → X)) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → X), P (x ∘ π) = P x

private theorem permAvg_isFDPTest {n : ℕ} {X : Type*} {f : ℝ → ℝ}
    (hf : IsSymmetricTradeOff f) {φ : (Fin n → X) → I} (hφ : IsFDPTest HammingAdjacent φ f)
    {φ' : (Fin n → X) → I}
    (hval : ∀ x, (φ' x : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), (φ (x ∘ π) : ℝ)) :
    IsFDPTest HammingAdjacent φ' f := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  rw [isFDPTest_iff (fun _ _ h => h.symm) hf]
  have hφ_ineq := (isFDPTest_iff (fun _ _ h => h.symm) hf).mp hφ
  intro x y hxy
  rw [hval x, hval y]
  have hconv := hf.1.1.map_sum_le (t := Finset.univ)
    (w := fun _ : Equiv.Perm (Fin n) => (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹)
    (p := fun π : Equiv.Perm (Fin n) => (φ (y ∘ π) : ℝ))
    (fun _ _ => inv_nonneg.mpr hcard_pos.le)
    (by simp [hcard_pos.ne'])
    (fun π _ => (φ (y ∘ π)).property)
  have hsum_y : ∑ π : Equiv.Perm (Fin n),
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ • (φ (y ∘ π) : ℝ) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), (φ (y ∘ π) : ℝ) := by
    simp [Finset.mul_sum]
  rw [hsum_y] at hconv
  have hadj_π : ∀ π : Equiv.Perm (Fin n), HammingAdjacent (x ∘ π) (y ∘ π) :=
    fun π _ hi _ hj => π.injective (hxy hi hj)
  have h1 : ∑ π : Equiv.Perm (Fin n), (φ (x ∘ π) : ℝ) ≤
      ∑ π : Equiv.Perm (Fin n), (1 - f (φ (y ∘ π))) :=
    Finset.sum_le_sum fun π _ => hφ_ineq (hadj_π π)
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcard_pos.le)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    mul_sub, inv_mul_cancel₀ hcard_pos.ne'] at h2
  simp only [smul_eq_mul, Finset.mul_sum] at hconv h2 ⊢
  linarith

/-- **Exchangeable symmetrization of `f`-DP tests** ([AwanVadhan2023, Lemma 4.7, p. 13]):
for any `f`-DP test `φ` on `Fin n → X` under Hamming adjacency, the permutation-averaged test
`φ'(x) = (n! : ℝ)⁻¹ * ∑ π, φ (x ∘ π)` is permutation-invariant, satisfies `f`-DP, and preserves
expectations under every exchangeable distribution `P`. -/
theorem exists_exchangeable_isFDPTest {n : ℕ} {X : Type*} [Fintype X]
    {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) {φ : (Fin n → X) → I}
    (hφ : IsFDPTest HammingAdjacent φ f) :
    ∃ φ' : (Fin n → X) → I,
      (∀ (π : Equiv.Perm (Fin n)) (x : Fin n → X), φ' (x ∘ π) = φ' x) ∧
      IsFDPTest HammingAdjacent φ' f ∧
      ∀ P : PMF (Fin n → X), IsExchangeable P →
        PMF.expect P (fun x => (φ' x : ℝ)) = PMF.expect P (fun x => (φ x : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  let avg : (Fin n → X) → ℝ := fun x =>
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), (φ (x ∘ π) : ℝ)
  have havg_mem : ∀ x, avg x ∈ Icc (0 : ℝ) 1 := fun x => by
    refine ⟨mul_nonneg (inv_nonneg.mpr hcard_pos.le)
      (Finset.sum_nonneg fun π _ => (φ (x ∘ π)).property.1), ?_⟩
    rw [inv_mul_le_iff₀ hcard_pos, mul_one]
    calc ∑ π : Equiv.Perm (Fin n), (φ (x ∘ π) : ℝ)
        ≤ ∑ _π : Equiv.Perm (Fin n), (1 : ℝ) :=
          Finset.sum_le_sum fun π _ => (φ (x ∘ π)).property.2
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by simp
  let φ' : (Fin n → X) → I := fun x => ⟨avg x, havg_mem x⟩
  refine ⟨φ', ?_, permAvg_isFDPTest hf hφ (fun _ => rfl), ?_⟩
  · intro τ x
    apply Subtype.ext
    change avg (x ∘ τ) = avg x
    simp only [avg]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun π => rfl
  · intro P hP
    have hterm : ∀ π : Equiv.Perm (Fin n),
        ∑ x : Fin n → X, (P x).toReal * (φ (x ∘ π) : ℝ) =
          PMF.expect P (fun x => (φ x : ℝ)) := by
      intro π
      refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl X))
        (fun x : Fin n → X => (P x).toReal * (φ (x ∘ π) : ℝ))
        (fun y : Fin n → X => (P y).toReal * (φ y : ℝ)) fun x => ?_
      have hcomp : Equiv.arrowCongr π.symm (Equiv.refl X) x = x ∘ π := rfl
      rw [hcomp, hP π x]
    change ∑ x : Fin n → X, (P x).toReal * avg x = PMF.expect P (fun x => (φ x : ℝ))
    simp only [avg, mul_left_comm _ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hcard_pos.ne', one_mul]

/-- The count of `true` entries `∑ i, x_i` of a binary dataset `x : Fin n → Bool`. -/
@[expose] def countTrue {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

/-- The induced distribution of `countTrue x` on `Fin (n + 1)` under `P : PMF (Fin n → Bool)`. -/
@[expose] noncomputable def binSumPMF {n : ℕ} (P : PMF (Fin n → Bool)) (k : Fin (n + 1)) : ℝ :=
  ∑ x : Fin n → Bool, if countTrue x = k.val then (P x).toReal else 0

private theorem countTrue_le {n : ℕ} (x : Fin n → Bool) : countTrue x ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

private theorem exists_perm_of_countTrue_eq {n : ℕ} {x y : Fin n → Bool}
    (h : countTrue x = countTrue y) : ∃ π : Equiv.Perm (Fin n), x ∘ π = y := by
  let Sx : Finset (Fin n) := Finset.univ.filter fun i => x i = true
  let Sy : Finset (Fin n) := Finset.univ.filter fun i => y i = true
  have hcard1 : Fintype.card {i : Fin n // i ∈ Sx} = Fintype.card {i : Fin n // i ∈ Sy} := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact h
  have hcard2 : Fintype.card {i : Fin n // i ∉ Sx} = Fintype.card {i : Fin n // i ∉ Sy} := by
    have hx := Fintype.card_subtype_compl (p := fun i : Fin n => i ∈ Sx)
    have hy := Fintype.card_subtype_compl (p := fun i : Fin n => i ∈ Sy)
    omega
  let e1 : {i : Fin n // i ∈ Sx} ≃ {i : Fin n // i ∈ Sy} := Fintype.equivOfCardEq hcard1
  let e2 : {i : Fin n // i ∉ Sx} ≃ {i : Fin n // i ∉ Sy} := Fintype.equivOfCardEq hcard2
  let e : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ Sx)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ Sy)))
  refine ⟨e.symm, ?_⟩
  funext i
  change x (e.symm i) = y i
  by_cases hi : i ∈ Sy
  · have hmem : e.symm i ∈ Sx := by
      have : e.symm i = (e1.symm ⟨i, hi⟩).val := by simp [e, hi]
      rw [this]
      exact (e1.symm ⟨i, hi⟩).property
    simp only [Sx, Sy, Finset.mem_filter, Finset.mem_univ, true_and] at hi hmem
    rw [hi, hmem]
  · have hmem : e.symm i ∉ Sx := by
      have : e.symm i = (e2.symm ⟨i, hi⟩).val := by simp [e, hi]
      rw [this]
      exact (e2.symm ⟨i, hi⟩).property
    simp only [Sx, Sy, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hi hmem
    rw [hi, hmem]

/-- `countTrue` has sensitivity at most `1` under Hamming adjacency. -/
theorem sensitivity_countTrue (n : ℕ) :
    Sensitivity HammingAdjacent (fun x : Fin n → Bool => (countTrue x : ℝ)) 1 := by
  intro x y hxy
  by_cases heq : x = y
  · simp [heq]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
    have hupd := hxy.eq_update hi
    have hsub : ∀ a b : Fin n → Bool, b = Function.update a i (b i) →
        countTrue a ≤ countTrue b + 1 := by
      intro a b hab
      have hinc : (Finset.univ.filter fun j => a j = true) ⊆
          insert i (Finset.univ.filter fun j => b j = true) := by
        intro j hj
        by_cases hji : j = i
        · simp [hji]
        · rw [Finset.mem_insert]
          right
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [hab, Function.update_of_ne hji]
          exact hj
      exact (Finset.card_le_card hinc).trans (Finset.card_insert_le _ _)
    have h1 : (countTrue x : ℝ) ≤ (countTrue y : ℝ) + 1 := by
      exact_mod_cast hsub x y hupd
    have h2 : (countTrue y : ℝ) ≤ (countTrue x : ℝ) + 1 := by
      exact_mod_cast hsub y x (hxy.symm.eq_update hi.symm)
    rw [abs_sub_le_iff]
    constructor <;> linarith

private theorem expect_comp_countTrue {n : ℕ} (P : PMF (Fin n → Bool)) (g : ℕ → ℝ) :
    PMF.expect P (fun x => g (countTrue x)) =
      ∑ k : Fin (n + 1), binSumPMF P k * g k.val := by
  simp only [binSumPMF, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single ⟨countTrue x, Nat.lt_succ_of_le (countTrue_le x)⟩]
  · simp
  · intro k _ hne
    have hneq : countTrue x ≠ k.val := fun h => hne (Fin.ext h.symm)
    simp [hneq]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem binSumPMF_nonneg {n : ℕ} (P : PMF (Fin n → Bool)) (k : Fin (n + 1)) :
    0 ≤ binSumPMF P k :=
  Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

private theorem binSumPMF_mlr {n : ℕ} {P Q : PMF (Fin n → Bool)}
    (hmlr : ∀ x y : Fin n → Bool, countTrue x ≤ countTrue y →
      (Q x).toReal * (P y).toReal ≤ (Q y).toReal * (P x).toReal)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    binSumPMF Q i * binSumPMF P j ≤ binSumPMF Q j * binSumPMF P i := by
  simp only [binSumPMF, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => ?_
  split_ifs with hx hy
  · refine hmlr x y ?_
    rw [hx, hy]
    exact hij
  · simp
  · simp
  · simp

private theorem exists_binary_step_pair {n : ℕ} {k : ℕ} (hk : k < n) :
    ∃ x y : Fin n → Bool, HammingAdjacent x y ∧ countTrue x = k ∧ countTrue y = k + 1 := by
  let x : Fin n → Bool := fun i => decide (i.val < k)
  let y : Fin n → Bool := Function.update x ⟨k, hk⟩ true
  have hx : countTrue x = k := by
    have hcard : (Finset.univ.filter fun i : Fin n => i.val < k).card = k := by
      refine (Finset.card_bij (fun (i : Fin n) _ => i.val) ?_ ?_ ?_).trans (Finset.card_range k)
      · intro i hi
        simpa [Finset.mem_range] using hi
      · intro i _ j _ hij
        exact Fin.ext hij
      · intro r hr
        have hrn : r < n := (Finset.mem_range.mp hr).trans hk
        exact ⟨⟨r, hrn⟩, by simpa using Finset.mem_range.mp hr, rfl⟩
    simpa [countTrue, x] using hcard
  have hy : countTrue y = k + 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin n => y i = true) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n => x i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, y]
      by_cases hi : i = ⟨k, hk⟩
      · subst hi
        simp
      · rw [Function.update_of_ne hi]
        simp [hi]
    have hnot : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => x i = true) := by
      simp [x]
    rw [countTrue, hfilt, Finset.card_insert_of_notMem hnot, ← countTrue, hx]
  exact ⟨x, y, hammingAdjacent_update x ⟨k, hk⟩ true, hx, hy⟩

private theorem neymanPearson_mlr_fin {n : ℕ} {p q φ ψ : Fin (n + 1) → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hmlr : ∀ i j, i ≤ j → q i * p j ≤ q j * p i)
    (hlevel : ∑ i, p i * ψ i ≤ ∑ i, p i * φ i)
    {zm : Fin (n + 1)} (hlo : ∀ i, i < zm → φ i ≤ ψ i) (hhi : ∀ i, zm ≤ i → ψ i ≤ φ i)
    (hpos : ∃ j, zm ≤ j ∧ 0 < p j) :
    ∑ i, q i * ψ i ≤ ∑ i, q i * φ i := by
  classical
  have hex_nat : ∃ m : ℕ, ∃ hm : m < n + 1, zm.val ≤ m ∧ 0 < p ⟨m, hm⟩ := by
    obtain ⟨j, hj, hpj⟩ := hpos
    exact ⟨j.val, j.isLt, hj, hpj⟩
  set m0 := Nat.find hex_nat
  obtain ⟨hm0_lt, hzm_m0, hpm0⟩ := Nat.find_spec hex_nat
  let j0 : Fin (n + 1) := ⟨m0, hm0_lt⟩
  let c : ℝ := q j0 / p j0
  have hc0 : 0 ≤ c := div_nonneg (hq j0) hpm0.le
  have hpt : ∀ i : Fin (n + 1), 0 ≤ (φ i - ψ i) * (q i - c * p i) := by
    intro i
    rcases lt_or_ge i j0 with hij | hji
    · have hqle : q i ≤ c * p i := by
        rw [show c * p i = q j0 * p i / p j0 by ring, le_div_iff₀ hpm0]
        exact hmlr i j0 hij.le
      rcases lt_or_ge i zm with hiz | hzi
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hlo i hiz)) (sub_nonpos.mpr hqle)
      · have hpi0 : p i = 0 := by
          by_contra hne
          have hpos_i : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hne)
          exact (not_le_of_gt hij) (Nat.find_min' hex_nat ⟨i.isLt, hzi, hpos_i⟩)
        have hqi0 : q i = 0 := by
          have hmul := hmlr i j0 hij.le
          rw [hpi0, mul_zero] at hmul
          exact le_antisymm (nonpos_of_mul_nonpos_left hmul hpm0) (hq i)
        simp [hpi0, hqi0]
    · have hqge : c * p i ≤ q i := by
        rw [show c * p i = q j0 * p i / p j0 by ring, div_le_iff₀ hpm0]
        exact hmlr j0 i hji
      exact mul_nonneg (sub_nonneg.mpr (hhi i (le_trans hzm_m0 hji))) (sub_nonneg.mpr hqge)
  have hsum : 0 ≤ ∑ i : Fin (n + 1), (φ i - ψ i) * (q i - c * p i) :=
    Finset.sum_nonneg fun i _ => hpt i
  have hexp : ∑ i : Fin (n + 1), (φ i - ψ i) * (q i - c * p i) =
      (∑ i, q i * φ i - ∑ i, q i * ψ i) - c * (∑ i, p i * φ i - ∑ i, p i * ψ i) := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    have h1 : ∑ i : Fin (n + 1), φ i * q i = ∑ i, q i * φ i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : ∑ i : Fin (n + 1), ψ i * q i = ∑ i, q i * ψ i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h3 : ∑ i : Fin (n + 1), φ i * (c * p i) = ∑ i, c * (p i * φ i) :=
      Finset.sum_congr rfl fun i _ => by ring
    have h4 : ∑ i : Fin (n + 1), ψ i * (c * p i) = ∑ i, c * (p i * ψ i) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, h3, h4]
  rw [hexp] at hsum
  have hmul : 0 ≤ c * (∑ i, p i * φ i - ∑ i, p i * ψ i) :=
    mul_nonneg hc0 (sub_nonneg.mpr hlevel)
  linarith

private theorem ump_binary_crossing_exists {n : ℕ} {p φk ψk : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hψ0 : ∀ k, 0 ≤ ψk k) {y : ℕ}
    (hφ_zero : ∀ k : Fin (n + 1), k.val < y → φk k = 0)
    (hsum_pos : 0 < ∑ k : Fin (n + 1), p k * φk k)
    (hsum_le : ∑ k : Fin (n + 1), p k * ψk k ≤ ∑ k : Fin (n + 1), p k * φk k) :
    ∃ r : ℕ, ∃ hr : r < n + 1, y ≤ r ∧ ψk ⟨r, hr⟩ ≤ φk ⟨r, hr⟩ := by
  by_contra hall
  push Not at hall
  have hex_k : ∃ k : Fin (n + 1), y ≤ k.val ∧ 0 < p k := by
    by_contra hno
    push Not at hno
    have h0 : ∑ k : Fin (n + 1), p k * φk k = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rcases lt_or_ge k.val y with hlt | hge
        · rw [hφ_zero k hlt, mul_zero]
        · rw [le_antisymm (hno k hge) (hp k), zero_mul]
    linarith
  obtain ⟨k0, hk0_ge, hk0_pos⟩ := hex_k
  have hlt_sum : ∑ k : Fin (n + 1), p k * φk k < ∑ k : Fin (n + 1), p k * ψk k := by
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k0, Finset.mem_univ _, ?_⟩
    · rcases lt_or_ge k.val y with hlt | hge
      · rw [hφ_zero k hlt]
        exact mul_le_mul_of_nonneg_left (hψ0 k) (hp k)
      · exact mul_le_mul_of_nonneg_left (hall k.val k.isLt hge).le (hp k)
    · exact mul_lt_mul_of_pos_left (hall k0.val k0.isLt hk0_ge) hk0_pos
  linarith

private theorem ump_binary_crossing_tail_pos {n : ℕ} {p φk ψk : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 ≤ p k) {y : ℕ} {zm : Fin (n + 1)}
    (hφ_zero : ∀ k : Fin (n + 1), k.val < y → φk k = 0)
    (hlo : ∀ i : Fin (n + 1), i < zm → φk i ≤ ψk i)
    (hlt_mid : ∀ k : Fin (n + 1), y ≤ k.val → k < zm → φk k < ψk k)
    (hsum_pos : 0 < ∑ k : Fin (n + 1), p k * φk k)
    (hsum_le : ∑ k : Fin (n + 1), p k * ψk k ≤ ∑ k : Fin (n + 1), p k * φk k) :
    ∃ j : Fin (n + 1), zm ≤ j ∧ 0 < p j := by
  by_contra hall
  push Not at hall
  have hlt_k : ∃ k : Fin (n + 1), y ≤ k.val ∧ k < zm ∧ 0 < p k := by
    by_contra hno
    push Not at hno
    have h0 : ∑ k : Fin (n + 1), p k * φk k = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rcases lt_or_ge k.val y with hlt | hge
        · rw [hφ_zero k hlt, mul_zero]
        · rcases lt_or_ge k zm with hkz | hzk
          · rw [le_antisymm (hno k hge hkz) (hp k), zero_mul]
          · rw [le_antisymm (hall k hzk) (hp k), zero_mul]
    linarith
  obtain ⟨k0, hk0_y, hk0_z, hk0_pos⟩ := hlt_k
  have hlt_sum : ∑ k : Fin (n + 1), p k * φk k < ∑ k : Fin (n + 1), p k * ψk k := by
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k0, Finset.mem_univ _, ?_⟩
    · rcases lt_or_ge k zm with hkz | hzk
      · exact mul_le_mul_of_nonneg_left (hlo k hkz) (hp k)
      · rw [le_antisymm (hall k hzk) (hp k), zero_mul, zero_mul]
    · exact mul_lt_mul_of_pos_left (hlt_mid k0 hk0_y hk0_z) hk0_pos
  linarith

private theorem ump_binary_crossing {n : ℕ} {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    {μ : Measure ℝ} (hμ : IsCND μ f) {p : Fin (n + 1) → ℝ} (hp : ∀ k, 0 ≤ p k)
    {α m : ℝ} (hα : 0 < α)
    {ψk : Fin (n + 1) → ℝ} (hψ0 : ∀ k, 0 ≤ ψk k) (hψ1 : ∀ k, ψk k ≤ 1)
    (hstep : ∀ (k : ℕ) (hk : k < n),
      ψk ⟨k + 1, Nat.succ_lt_succ hk⟩ ≤ 1 - f (ψk ⟨k, Nat.lt_succ_of_lt hk⟩))
    (hP_φ : ∑ k : Fin (n + 1), p k * cdf μ ((k.val : ℝ) - m) = α)
    (hP_ψ : ∑ k : Fin (n + 1), p k * ψk k ≤ α) :
    ∃ zm : Fin (n + 1),
      (∀ i, i < zm → cdf μ ((i.val : ℝ) - m) ≤ ψk i) ∧
      (∀ i, zm ≤ i → ψk i ≤ cdf μ ((i.val : ℝ) - m)) ∧
      (∃ j, zm ≤ j ∧ 0 < p j) := by
  classical
  let φk : Fin (n + 1) → ℝ := fun k => cdf μ ((k.val : ℝ) - m)
  have hex_y : ∃ r : ℕ, ∃ hr : r < n + 1, 0 < φk ⟨r, hr⟩ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k : Fin (n + 1), p k * φk k ≤ 0 :=
      Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hp k) (hall k.val k.isLt)
    linarith
  set y := Nat.find hex_y
  obtain ⟨hy_lt, hφy_pos⟩ := Nat.find_spec hex_y
  have hφ_zero : ∀ k : Fin (n + 1), k.val < y → φk k = 0 := fun k hk =>
    le_antisymm (not_lt.mp fun hpos => (Nat.find_min hex_y hk) ⟨k.isLt, hpos⟩) (cdf_nonneg μ _)
  have hφ_pos_ge : ∀ k : Fin (n + 1), y ≤ k.val → 0 < φk k := fun k hk =>
    hφy_pos.trans_le (monotone_cdf μ (by
      have hle : (y : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hk
      linarith))
  have hex_zm := ump_binary_crossing_exists hp hψ0 hφ_zero (hP_φ.symm ▸ hα)
    (hP_ψ.trans_eq hP_φ.symm)
  set zm_nat := Nat.find hex_zm
  obtain ⟨hzm_lt, hy_zm, hψzm⟩ := Nat.find_spec hex_zm
  let zm : Fin (n + 1) := ⟨zm_nat, hzm_lt⟩
  have hlt_mid : ∀ k : Fin (n + 1), y ≤ k.val → k < zm → φk k < ψk k := fun k hky hkz => by
    by_contra hnot
    exact (Nat.find_min hex_zm hkz) ⟨k.isLt, hky, not_lt.mp hnot⟩
  have hlo : ∀ i : Fin (n + 1), i < zm → φk i ≤ ψk i := fun i hi => by
    rcases lt_or_ge i.val y with hlt | hge
    · rw [hφ_zero i hlt]
      exact hψ0 i
    · exact (hlt_mid i hge hi).le
  have hhi : ∀ i : Fin (n + 1), zm ≤ i → ψk i ≤ φk i := by
    intro ⟨r, hr⟩ hzr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show zm_nat ≤ r from hzr)
    induction d with
    | zero => exact hψzm
    | succ d ih =>
      have hlt : zm_nat + d < n := by omega
      have hih := ih (Nat.lt_succ_of_lt hlt) (Nat.le_add_right zm_nat d)
      have heq : ((zm_nat + d + 1 : ℕ) : ℝ) - m - 1 = ((zm_nat + d : ℕ) : ℝ) - m := by
        push_cast
        ring
      have hφ_pos : 0 < cdf μ (((zm_nat + d + 1 : ℕ) : ℝ) - m - 1) := by
        rw [heq]
        exact hφ_pos_ge ⟨zm_nat + d, Nat.lt_succ_of_lt hlt⟩ (le_trans hy_zm (Nat.le_add_right _ _))
      have hrec : φk ⟨zm_nat + d + 1, hr⟩ = 1 - f (φk ⟨zm_nat + d, Nat.lt_succ_of_lt hlt⟩) := by
        have h1 := hμ.cdf_eq_one_sub_of_pos hf.1 hφ_pos
        rw [heq] at h1
        exact h1
      have hanti := hf.1.2.2.1 ⟨hψ0 _, hψ1 _⟩ ⟨cdf_nonneg μ _, cdf_le_one μ _⟩ hih
      calc ψk ⟨zm_nat + d + 1, hr⟩
          ≤ 1 - f (ψk ⟨zm_nat + d, Nat.lt_succ_of_lt hlt⟩) := hstep (zm_nat + d) hlt
        _ ≤ 1 - f (φk ⟨zm_nat + d, Nat.lt_succ_of_lt hlt⟩) := by linarith
        _ = φk ⟨zm_nat + d + 1, hr⟩ := hrec.symm
  exact ⟨zm, hlo, hhi,
    ump_binary_crossing_tail_pos hp hφ_zero hlo hlt_mid (hP_φ.symm ▸ hα) (hP_ψ.trans_eq hP_φ.symm)⟩

private theorem ump_binary_test_optimality {n : ℕ} {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    {μ : Measure ℝ} (hμ : IsCND μ f) {P Q : PMF (Fin n → Bool)}
    (hP : IsExchangeable P) (hQ : IsExchangeable Q)
    (hmlr : ∀ x y : Fin n → Bool, countTrue x ≤ countTrue y →
      (Q x).toReal * (P y).toReal ≤ (Q y).toReal * (P x).toReal)
    {α m : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hlevel : PMF.expect P (fun x => cdf μ ((countTrue x : ℝ) - m)) = α)
    {ψ : (Fin n → Bool) → I} (hψ_fdp : IsFDPTest HammingAdjacent ψ f)
    (hψ_level : PMF.expect P (fun x => (ψ x : ℝ)) ≤ α) :
    PMF.expect Q (fun x => (ψ x : ℝ)) ≤
      PMF.expect Q (fun x => cdf μ ((countTrue x : ℝ) - m)) := by
  classical
  obtain ⟨ψ', hψ'_perm, hψ'_fdp, hψ'_exp⟩ := exists_exchangeable_isFDPTest hf hψ_fdp
  rw [← hψ'_exp Q hQ]
  rw [← hψ'_exp P hP] at hψ_level
  let xrep : ℕ → Fin n → Bool := fun k i => decide (i.val < k)
  have hxrep : ∀ k ≤ n, countTrue (xrep k) = k := fun k hk => by
    have hcard : (Finset.univ.filter fun i : Fin n => i.val < k).card = k := by
      refine (Finset.card_bij (fun (i : Fin n) _ => i.val) ?_ ?_ ?_).trans (Finset.card_range k)
      · intro i hi
        simpa [Finset.mem_range] using hi
      · intro i _ j _ hij
        exact Fin.ext hij
      · intro r hr
        exact ⟨⟨r, (Finset.mem_range.mp hr).trans_le hk⟩,
          by simpa using Finset.mem_range.mp hr, rfl⟩
    simpa [countTrue, xrep] using hcard
  let ψk : Fin (n + 1) → ℝ := fun k => (ψ' (xrep k.val) : ℝ)
  have hψ'_eq : ∀ x : Fin n → Bool,
      (ψ' x : ℝ) = ψk ⟨countTrue x, Nat.lt_succ_of_le (countTrue_le x)⟩ := by
    intro x
    obtain ⟨π, hπ⟩ := exists_perm_of_countTrue_eq (hxrep (countTrue x) (countTrue_le x))
    have heq := hψ'_perm π (xrep (countTrue x))
    rw [hπ] at heq
    exact congrArg Subtype.val heq
  have hexp_ψ' : ∀ R : PMF (Fin n → Bool),
      PMF.expect R (fun x => (ψ' x : ℝ)) = ∑ k : Fin (n + 1), binSumPMF R k * ψk k := by
    intro R
    have hfun : (fun x => (ψ' x : ℝ)) =
        fun x => (fun k => if hk : k < n + 1 then ψk ⟨k, hk⟩ else 0) (countTrue x) := by
      funext x
      rw [hψ'_eq x]
      simp [Nat.lt_succ_of_le (countTrue_le x)]
    rw [hfun, expect_comp_countTrue R (fun k => if hk : k < n + 1 then ψk ⟨k, hk⟩ else 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.isLt]
  have hP_φ : ∑ k : Fin (n + 1), binSumPMF P k * cdf μ ((k.val : ℝ) - m) = α :=
    (expect_comp_countTrue P (fun k => cdf μ ((k : ℝ) - m))).symm.trans hlevel
  have hstep_ψ : ∀ (k : ℕ) (hk : k < n), ψk ⟨k + 1, Nat.succ_lt_succ hk⟩ ≤
      1 - f (ψk ⟨k, Nat.lt_succ_of_lt hk⟩) := by
    intro k hk
    obtain ⟨x, y', hadj, hx, hy'⟩ := exists_binary_step_pair hk
    have hineq := (isFDPTest_iff (fun _ _ h => h.symm) hf).mp hψ'_fdp hadj.symm
    rw [hψ'_eq y', hψ'_eq x] at hineq
    simpa [hx, hy'] using hineq
  obtain ⟨zm, hlo, hhi, hpos_j⟩ := ump_binary_crossing hf hμ (binSumPMF_nonneg P) hα.1
    (fun k => (ψ' (xrep k.val)).property.1) (fun k => (ψ' (xrep k.val)).property.2)
    hstep_ψ hP_φ (hexp_ψ' P ▸ hψ_level)
  rw [expect_comp_countTrue Q (fun k => cdf μ ((k : ℝ) - m)), hexp_ψ' Q]
  exact neymanPearson_mlr_fin (binSumPMF_nonneg P) (binSumPMF_nonneg Q)
    (fun _ _ hij => binSumPMF_mlr hmlr hij) (by linarith [hexp_ψ' P]) hlo hhi hpos_j

private theorem cnd_cdf_step_le_one_sub {μ : Measure ℝ} {f : ℝ → ℝ} (hμ : IsCND μ f) (x : ℝ) :
    cdf μ x ≤ 1 - f (cdf μ (x - 1)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have htest := tradeOff_le_one_sub_measureReal (μ.map (· + (1 : ℝ))) μ (measurableSet_Iic (a := x))
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic] at htest
  have hpre : (· + (1 : ℝ)) ⁻¹' Iic x = Iic (x - 1) := by
    ext z
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  rw [hpre, ← cdf_eq_real, ← cdf_eq_real] at htest
  have hcomm := tradeOff_shift_comm_of_map_neg hμ.map_neg_eq 1 (cdf_nonneg μ (x - 1))
  have h1 := hμ.tradeOff_shift_ge 1 ⟨zero_le_one, le_rfl⟩ (cdf μ (x - 1))
    ⟨cdf_nonneg μ _, cdf_le_one μ _⟩
  linarith

private theorem cnd_binary_recurrence_form {n : ℕ} {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    {μ : Measure ℝ} (hμ : IsCND μ f) {P : PMF (Fin n → Bool)} {α m : ℝ} (hα : 0 < α)
    (hGm : PMF.expect P (fun x => cdf μ ((countTrue x : ℝ) - m)) = α) :
    ∃ y : Fin (n + 1), ∃ c : ℝ, 0 < c ∧ (0 < y.val → c ≤ 1 - f 0) ∧ (f 0 = 1 → y.val = 0) ∧
      ∀ k : Fin (n + 1),
        (k.val < y.val → cdf μ ((k.val : ℝ) - m) = 0) ∧
        (k.val = y.val → cdf μ ((k.val : ℝ) - m) = c) ∧
        (y.val < k.val → cdf μ ((k.val : ℝ) - m) = 1 - f (cdf μ (((k.val - 1 : ℕ) : ℝ) - m))) := by
  classical
  have hex_pos : ∃ r : ℕ, ∃ hr : r < n + 1, 0 < cdf μ ((r : ℝ) - m) := by
    by_contra hall
    push Not at hall
    have h0 : PMF.expect P (fun x => cdf μ ((countTrue x : ℝ) - m)) ≤ 0 :=
      Finset.sum_nonpos fun x _ =>
        mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
          (hall (countTrue x) (Nat.lt_succ_of_le (countTrue_le x)))
    linarith
  set y_nat := Nat.find hex_pos
  obtain ⟨hy_lt, hy_pos⟩ := Nat.find_spec hex_pos
  have hprev_zero : 0 < y_nat → cdf μ ((y_nat : ℝ) - m - 1) = 0 := fun hy0 => by
    have hsub1 : (y_nat : ℝ) - m - 1 = ((y_nat - 1 : ℕ) : ℝ) - m := by
      rw [Nat.cast_sub hy0, Nat.cast_one]
      ring
    rw [hsub1]
    exact le_antisymm
      (not_lt.mp fun hp => (Nat.find_min hex_pos (Nat.sub_lt hy0 one_pos))
        ⟨(Nat.sub_lt hy0 one_pos).trans hy_lt, hp⟩)
      (cdf_nonneg μ _)
  refine ⟨⟨y_nat, hy_lt⟩, cdf μ ((y_nat : ℝ) - m), hy_pos, ?_, ?_, ?_⟩
  · intro hy0
    have hstep := cnd_cdf_step_le_one_sub hμ ((y_nat : ℝ) - m)
    rwa [hprev_zero hy0] at hstep
  · intro hf0
    by_contra hne
    have hstep := cnd_cdf_step_le_one_sub hμ ((y_nat : ℝ) - m)
    rw [hprev_zero (Nat.pos_of_ne_zero hne), hf0] at hstep
    linarith
  · intro k
    refine ⟨fun hlt => ?_, fun heq => by rw [heq], fun hgt => ?_⟩
    · exact le_antisymm
        (not_lt.mp fun hp => (Nat.find_min hex_pos hlt) ⟨k.isLt, hp⟩) (cdf_nonneg μ _)
    · have hgt' : y_nat < k.val := hgt
      have hk1 : 1 ≤ k.val := by omega
      have hsub : (k.val : ℝ) - m - 1 = ((k.val - 1 : ℕ) : ℝ) - m := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
        ring
      have hprev_pos : 0 < cdf μ ((k.val : ℝ) - m - 1) := by
        rw [hsub]
        have hle : (y_nat : ℝ) ≤ ((k.val - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : y_nat ≤ k.val - 1)
        exact hy_pos.trans_le (monotone_cdf μ (by linarith))
      simpa [hsub] using hμ.cdf_eq_one_sub_of_pos hf.1 hprev_pos

private theorem tendsto_finset_sum_real {ι : Type*} {l : Filter ℝ} (s : Finset ι)
    {g : ι → ℝ → ℝ} {c : ι → ℝ} (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 (c i))) :
    Tendsto (fun t => ∑ i ∈ s, g i t) l (𝓝 (∑ i ∈ s, c i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons a s ha ih =>
    have heq : (fun t => ∑ i ∈ s.cons a ha, g i t) = fun t => g a t + ∑ i ∈ s, g i t := by
      funext t
      exact Finset.sum_cons ha
    rw [heq, Finset.sum_cons ha]
    exact (hg a (Finset.mem_cons_self a s)).add
      (ih fun i hi => hg i (Finset.mem_cons.mpr (Or.inr hi)))

private theorem continuous_and_limits_expect_cdf {n : ℕ} {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : IsCND μ f) (P : PMF (Fin n → Bool)) :
    Continuous (fun t : ℝ => PMF.expect P (fun x => cdf μ ((countTrue x : ℝ) - t))) ∧
      Antitone (fun t : ℝ => PMF.expect P (fun x => cdf μ ((countTrue x : ℝ) - t))) ∧
      Tendsto (fun t : ℝ => PMF.expect P (fun x => cdf μ ((countTrue x : ℝ) - t))) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => PMF.expect P (fun x => cdf μ ((countTrue x : ℝ) - t))) atBot (𝓝 1) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t₀
    exact tendsto_finset_sum_real Finset.univ fun x _ =>
      (continuous_const.mul
        (hμ.continuous_cdf.comp (continuous_const.sub continuous_id))).continuousAt
  · intro t₁ t₂ hle
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (monotone_cdf μ (by linarith)) ENNReal.toReal_nonneg
  · have hsum := tendsto_finset_sum_real (Finset.univ : Finset (Fin n → Bool))
      (c := fun _ => (0 : ℝ)) fun x _ => by
        have hsub : Tendsto (fun t : ℝ => (countTrue x : ℝ) - t) atTop atBot := by
          simpa [sub_eq_add_neg] using
            tendsto_atBot_add_const_left atTop (countTrue x : ℝ) tendsto_neg_atTop_atBot
        simpa using ((tendsto_cdf_atBot μ).comp hsub).const_mul (P x).toReal
    simpa [PMF.expect] using hsum
  · have hsum := tendsto_finset_sum_real (Finset.univ : Finset (Fin n → Bool))
      (c := fun x => (P x).toReal) fun x _ => by
        have hsub : Tendsto (fun t : ℝ => (countTrue x : ℝ) - t) atBot atTop := by
          simpa [sub_eq_add_neg] using
            tendsto_atTop_add_const_left atBot (countTrue x : ℝ) tendsto_neg_atBot_atTop
        simpa using ((tendsto_cdf_atTop μ).comp hsub).const_mul (P x).toReal
    simpa [PMF.expect, PMF.sum_toReal] using hsum

/-- **Most powerful `f`-DP test for exchangeable binary data** ([AwanVadhan2023, Theorem 4.8,
p. 14 & App. F, pp. 16–17]): for a nontrivial symmetric trade-off function `f`, a CND `μ` of `f`,
exchangeable binary distributions `P, Q : PMF (Fin n → Bool)` with monotone likelihood ratio in
`countTrue`, and `α ∈ (0, 1)`, there exists a threshold `m : ℝ` such that the test
`φ*(x) = F(countTrue x - m)`:
1. coincides with the piecewise recurrence form (Part 1: `0` below `y`, `c ∈ (0, 1 - f 0]` at `y`,
   and `1 - f (φ*(k - 1))` above `y`, with `y = 0` when `f 0 = 1`);
2. satisfies `IsFDPTest HammingAdjacent φ* f`, exact level `PMF.expect P φ* = α`, and maximizes
   power `PMF.expect Q` over all level-`α` `f`-DP tests `ψ` (Part 2);
3. agrees with the free private p-value `T(x) = countTrue x + N`, `p(t) = E_P[F(countTrue X - t)]`,
   in the exact sense that `T` is `f`-DP, `p` is an exact level-`α` p-value under `P`, and
   `{t | p t ≤ α} = Ici m` so `I(p(T) ≤ α) = I(T ≥ m)` has conditional law `Bern(φ*(x))` (Part 3).
-/
theorem exists_ump_fdp_binary_test {n : ℕ} {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    {μ : Measure ℝ} (hμ : IsCND μ f) {P Q : PMF (Fin n → Bool)}
    (hP : IsExchangeable P) (hQ : IsExchangeable Q)
    (hmlr : ∀ x y : Fin n → Bool, countTrue x ≤ countTrue y →
      (Q x).toReal * (P y).toReal ≤ (Q y).toReal * (P x).toReal)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ m : ℝ,
      let φ : (Fin n → Bool) → I := fun x =>
        ⟨cdf μ ((countTrue x : ℝ) - m), cdf_nonneg μ _, cdf_le_one μ _⟩
      let T : (Fin n → Bool) → Measure ℝ :=
        additiveNoiseMechanism (fun x => (countTrue x : ℝ)) 1 μ
      let p : ℝ → ℝ := fun t => PMF.expect P (fun x => cdf μ ((countTrue x : ℝ) - t))
      (∃ y : Fin (n + 1), ∃ c : ℝ,
        0 < c ∧ (0 < y.val → c ≤ 1 - f 0) ∧ (f 0 = 1 → y.val = 0) ∧
        ∀ k : Fin (n + 1),
          (k.val < y.val → cdf μ ((k.val : ℝ) - m) = 0) ∧
          (k.val = y.val → cdf μ ((k.val : ℝ) - m) = c) ∧
          (y.val < k.val → cdf μ ((k.val : ℝ) - m) = 1 - f (cdf μ (((k.val - 1 : ℕ) : ℝ) - m)))) ∧
      IsFDPTest HammingAdjacent φ f ∧
      PMF.expect P (fun x => (φ x : ℝ)) = α ∧
      (∀ ψ : (Fin n → Bool) → I, IsFDPTest HammingAdjacent ψ f →
        PMF.expect P (fun x => (ψ x : ℝ)) ≤ α →
        PMF.expect Q (fun x => (ψ x : ℝ)) ≤ PMF.expect Q (fun x => (φ x : ℝ))) ∧
      FDP HammingAdjacent T f ∧
      {t : ℝ | p t ≤ α} = Ici m ∧
      (∀ x : Fin n → Bool, (T x).real {t : ℝ | p t ≤ α} = (φ x : ℝ)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨hG_cont, hG_anti, hG_top, hG_bot⟩ := continuous_and_limits_expect_cdf hμ P
  let m : ℝ := sInf {t : ℝ | PMF.expect P (fun x => cdf μ ((countTrue x : ℝ) - t)) ≤ α}
  obtain ⟨hGm, hGset⟩ := survival_sublevel_eq_Ici hG_cont hG_anti hG_top hG_bot hα
  have hT : FDP HammingAdjacent (additiveNoiseMechanism (fun x => (countTrue x : ℝ)) 1 μ) f :=
    fdp_additiveNoiseMechanism_of_isCND (sensitivity_countTrue n) hμ
  have hIci : ∀ x : Fin n → Bool,
      (additiveNoiseMechanism (fun y => (countTrue y : ℝ)) 1 μ x).real (Ici m) =
        cdf μ ((countTrue x : ℝ) - m) := fun x => by
    have hfun : (fun z => (countTrue x : ℝ) + 1 * z) = fun z => (countTrue x : ℝ) + z := by
      funext z
      ring
    rw [additiveNoiseMechanism, hfun, measureReal_add_const_Ici hμ]
  refine ⟨m, cnd_binary_recurrence_form hf hμ hα.1 hGm, ?_, hGm, ?_, hT, hGset, ?_⟩
  · have hmap : ∀ x : Fin n → Bool,
        (additiveNoiseMechanism (fun y => (countTrue y : ℝ)) 1 μ x).map
          (fun t : ℝ => decide (m ≤ t)) =
          bernoulliMeasure true false
            ⟨cdf μ ((countTrue x : ℝ) - m), cdf_nonneg μ _, cdf_le_one μ _⟩ :=
      fun x => map_decide_ge_eq_bernoulliMeasure m _ (hIci x)
    simpa [IsFDPTest, hmap] using hT.map (measurable_decide_ge m)
  · intro ψ hψ_fdp hψ_level
    exact ump_binary_test_optimality hf hμ hP hQ hmlr hα hGm hψ_fdp hψ_level
  · intro x
    rw [hGset, hIci x]

end ExchangeableBinaryTests

/-! ### Non-vacuous and boundary witnesses -/

section Witnesses

-- Positive Gaussian CND witness (`μ = 1`) for a sensitivity-1 query.
private example :
    FDP (fun x y : ℝ => |x - y| ≤ 1)
      (additiveNoiseMechanism id 1 (gaussianReal 0 ((1 / 1 : ℝ) ^ 2).toNNReal))
      (gaussianTradeOff 1) :=
  fdp_additiveNoiseMechanism_of_isCND (fun _ _ hxy => hxy) (isCND_gaussianReal one_pos)

-- Positive Tulap CND witness (`ε = 1`, `δ = 1 / 10`) and pure-DP Laplace limit (`δ = 0`).
private example :
    IsCND (cndMeasure (approxDPTradeOff 1 (1 / 10))) (approxDPTradeOff 1 (1 / 10)) :=
  (isCND_tulap one_pos (by norm_num) (by norm_num)).1

private example :
    IsCND (cndMeasure (approxDPTradeOff 1 0)) (approxDPTradeOff 1 0) :=
  (isCND_tulap one_pos le_rfl zero_le_one).1

-- Falsification witness (`Example 3.2`): continuous Laplace at `ε = 1` is not a CND.
private example : ¬ IsCND (laplaceMeasure 0 (1 / 1)) (approxDPTradeOff 1 0) :=
  not_isCND_laplaceMeasure one_pos

-- Degenerate boundary witness: zero-sensitivity query (`Δ = 0`) and `δ = 1` (`f ≡ 0`, `c = 0`).
private example :
    FDP (fun x y : ℝ => x = y)
      (additiveNoiseMechanism (fun _ => (0 : ℝ)) 0 (cndMeasure (approxDPTradeOff 1 1)))
      (approxDPTradeOff 1 1) :=
  fdp_cndMechanism (fun _ _ _ => by simp)
    (isSymmetricTradeOff_approxDPTradeOff zero_le_one zero_le_one)
    (isNontrivialTradeOff_approxDPTradeOff zero_le_one zero_le_one (Or.inl one_pos))

-- Concrete Theorem 4.8 UMP binary test witness (`n = 2`, uniform null/alternative, `1`-GDP).
private example :
    ∃ m : ℝ,
      PMF.expect (PMF.uniformOfFintype (Fin 2 → Bool))
        (fun x => cdf (gaussianReal 0 ((1 / 1 : ℝ) ^ 2).toNNReal) ((countTrue x : ℝ) - m)) =
          1 / 2 := by
  have hunif : IsExchangeable (PMF.uniformOfFintype (Fin 2 → Bool)) := by
    intro π x
    simp [PMF.uniformOfFintype_apply]
  have hmlr : ∀ x y : Fin 2 → Bool, countTrue x ≤ countTrue y →
      (PMF.uniformOfFintype (Fin 2 → Bool) x).toReal *
        (PMF.uniformOfFintype (Fin 2 → Bool) y).toReal ≤
      (PMF.uniformOfFintype (Fin 2 → Bool) y).toReal *
        (PMF.uniformOfFintype (Fin 2 → Bool) x).toReal := fun _ _ _ => by
    simp [PMF.uniformOfFintype_apply]
  obtain ⟨m, -, -, hlevel, -, -, -, -⟩ := exists_ump_fdp_binary_test
    (isSymmetricTradeOff_gaussianTradeOff zero_le_one) (isCND_gaussianReal one_pos)
    hunif hunif hmlr (α := 1 / 2) (by norm_num)
  exact ⟨m, hlevel⟩

end Witnesses

end Cslib.Privacy
