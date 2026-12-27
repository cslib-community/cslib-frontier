/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy.Rate
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Foundations.Dynamics.BirkhoffSum.Pointwise
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# The process of a stationary transformation, and its Markov approximations

[Cover and Thomas, §16.8, p. 644][CoverThomas2006] present a stationary ergodic source as a
probability space `(Ω, P)` with a measure-preserving transformation `T`, the time shift, and a
random variable `X`; the process is `Xₙ = X ∘ Tⁿ`. When `X` takes finitely many values, the laws of
the blocks `(X₀, …, Xₙ₋₁)` form a `StationarySource`, so the process has the entropy rate and the
conditional entropies `Hₖ = H(Xₖ | X₀ … Xₖ₋₁)` of `Rate.lean`.

The `k`-th order Markov approximation of the probability of a block (16.180) is
`pₖ(x₀ … xₙ₋₁) = p(x₀ … xₖ₋₁) ∏_{i = k}^{n - 1} p(xᵢ | xᵢ₋ₖ … xᵢ₋₁)`, where the conditional
probabilities are those of the source. For an ergodic `T`, Birkhoff's theorem gives
`−(1/n) log pₖ(X₀ … Xₙ₋₁) → Hₖ` almost surely: the first half of the Markov-approximation lemma
[Cover and Thomas, Lemma 16.8.1, (16.187), p. 646][CoverThomas2006], with the book's proof
(16.189)–(16.190).

## Main definitions

* `Cslib.Probability.processBlock`: the block `(X₀, …, Xₙ₋₁)` of the process `Xᵢ = X ∘ Tⁱ`.
* `Cslib.Probability.StationarySource.ofMeasurePreserving`: the laws of these blocks, a
  stationary source.
* `Cslib.Probability.StationarySource.markovApprox`: the `k`-th order Markov approximation (16.180).

## Main results

* `Cslib.Probability.StationarySource.ae_tendsto_neg_logb_markovApprox`: for an ergodic `T`,
  `−(1/n) log₂ pₖ(X₀ … Xₙ₋₁) → Hₖ` almost surely.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], 2nd ed.,
  §16.8, pp. 644–647.
-/

@[expose] public section

open MeasureTheory Filter Topology Cslib.Probability.PMF

namespace Cslib.Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Finite α]

/-- The block `(X₀, …, Xₙ₋₁)` of the process `Xᵢ = X ∘ Tⁱ` at the point `ω`. -/
def processBlock (T : Ω → Ω) (X : Ω → α) (n : ℕ) (ω : Ω) : Fin n → α :=
  fun i => X (T^[i] ω)

omit [MeasurableSingletonClass α] [Finite α] in
theorem measurable_processBlock {T : Ω → Ω} {X : Ω → α} (hT : Measurable T) (hX : Measurable X)
    (n : ℕ) : Measurable (processBlock T X n) :=
  measurable_pi_iff.2 fun i => hX.comp (hT.iterate i)

namespace StationarySource

variable {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Ω} {X : Ω → α}

/-- The stationary source of the process `Xᵢ = X ∘ Tⁱ` for a measure-preserving `T`
(Cover and Thomas, §16.8, p. 644): the law of the first `n` letters is the law of
`(X₀, …, Xₙ₋₁)` under `P`. -/
noncomputable def ofMeasurePreserving (hT : MeasurePreserving T P P) (hX : Measurable X) :
    StationarySource α where
  block n := (P.map (processBlock T X n)).toPMF
  map_init n := by
    apply PMF.toMeasure_injective
    rw [← PMF.toMeasure_map _ _ .of_discrete, Measure.toPMF_toMeasure, Measure.toPMF_toMeasure,
      Measure.map_map .of_discrete (measurable_processBlock hT.measurable hX _)]
    rfl
  map_tail n := by
    apply PMF.toMeasure_injective
    rw [← PMF.toMeasure_map _ _ .of_discrete, Measure.toPMF_toMeasure, Measure.toPMF_toMeasure,
      Measure.map_map .of_discrete (measurable_processBlock hT.measurable hX _)]
    have : Fin.tail ∘ processBlock T X (n + 1) = processBlock T X n ∘ T :=
      funext fun ω => funext fun i => congrArg X (Function.iterate_succ_apply T i ω)
    rw [this, ← Measure.map_map (measurable_processBlock hT.measurable hX _) hT.measurable,
      hT.map_eq]

theorem toMeasure_block_ofMeasurePreserving (hT : MeasurePreserving T P P) (hX : Measurable X)
    (n : ℕ) : ((ofMeasurePreserving hT hX).block n).toMeasure = P.map (processBlock T X n) := by
  simp only [ofMeasurePreserving, Measure.toPMF_toMeasure]

end StationarySource

namespace StationarySource

variable (S : StationarySource α)

/-- The conditional probability `p(xₖ | x₀ … xₖ₋₁)` of the last letter of a block of length
`k + 1` given the others, under the source. It is `0` where the conditioning block has
probability `0`. -/
noncomputable def condProb (k : ℕ) (x : Fin (k + 1) → α) : ℝ :=
  (S.block (k + 1) x).toReal / (S.block k (Fin.init x)).toReal

/-- The `k`-th order Markov approximation of the probability of the first `n` letters of the
sequence `x` (Cover and Thomas, (16.180)):
`pₖ(x₀ … xₙ₋₁) = p(x₀ … xₖ₋₁) ∏_{i = k}^{n - 1} p(xᵢ | xᵢ₋ₖ … xᵢ₋₁)`. The source defines it for
`n ≥ k`; for `n < k` the product is empty. -/
noncomputable def markovApprox (k : ℕ) (x : ℕ → α) (n : ℕ) : ℝ :=
  (S.block k fun j => x j).toReal *
    ∏ i ∈ Finset.Ico k n, S.condProb k fun j => x (i - k + j)

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α] in
/-- A block is at most as likely as its prefix. -/
private lemma block_le_block_init {k : ℕ} (x : Fin (k + 1) → α) :
    S.block (k + 1) x ≤ S.block k (Fin.init x) := by
  classical
  rw [← S.map_init k, PMF.map_apply]
  refine le_trans ?_ (le_tsum _ x)
  simp

/-- The expected value of `−log₂ p(Xₖ | X₀ … Xₖ₋₁)` under the source is `Hₖ`. -/
private lemma sum_neg_logb_condProb [Fintype α] (k : ℕ) :
    ∑ x, (S.block (k + 1) x).toReal * -Real.logb 2 (S.condProb k x) =
      S.nextLetterEntropy k := by
  have hsplit : ∀ x, (S.block (k + 1) x).toReal * -Real.logb 2 (S.condProb k x) =
      Real.negMulLog (S.block (k + 1) x).toReal / Real.log 2 +
        (S.block (k + 1) x).toReal * Real.logb 2 (S.block k (Fin.init x)).toReal := by
    intro x
    by_cases hx : (S.block (k + 1) x).toReal = 0
    · simp [hx]
    have hpos : 0 < (S.block (k + 1) x).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
    have hinit : 0 < (S.block k (Fin.init x)).toReal := hpos.trans_le
      (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (S.block_le_block_init x))
    rw [condProb, Real.logb_div hpos.ne' hinit.ne', Real.negMulLog, Real.logb]
    ring
  have hinit : ∑ x : Fin (k + 1) → α,
      (S.block (k + 1) x).toReal * Real.logb 2 (S.block k (Fin.init x)).toReal =
        ∑ y : Fin k → α, (S.block k y).toReal * Real.logb 2 (S.block k y).toReal := by
    set f : (Fin k → α) → ℝ := fun y => Real.logb 2 (S.block k y).toReal
    have e : ∫ x, f (Fin.init x) ∂(S.block (k + 1)).toMeasure =
        ∫ y, f y ∂(S.block k).toMeasure := by
      rw [← S.map_init k, ← PMF.toMeasure_map _ _ .of_discrete,
        integral_map Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
    simpa only [PMF.integral_eq_sum, smul_eq_mul, f] using e
  rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_add_distrib, hinit,
    nextLetterEntropy_eq, entropy_eq_sum, entropy_eq_sum, ← Finset.sum_div, sub_eq_add_neg]
  congr 1
  rw [← neg_div, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Real.negMulLog, Real.logb]
  ring

end StationarySource

namespace StationarySource

variable {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Ω} {X : Ω → α}

/-- Almost surely, every block of the process has positive probability under its source. -/
private lemma ae_block_ne_zero (hT : MeasurePreserving T P P) (hX : Measurable X) (n : ℕ) :
    ∀ᵐ ω ∂P, (ofMeasurePreserving hT hX).block n (processBlock T X n ω) ≠ 0 := by
  have hmeas := measurable_processBlock hT.measurable hX n
  have h : (P.map (processBlock T X n)) {y | (ofMeasurePreserving hT hX).block n y = 0} = 0 := by
    rw [← toMeasure_block_ofMeasurePreserving hT hX n,
      PMF.toMeasure_apply_eq_zero_iff _ (.of_discrete)]
    exact Set.disjoint_left.2 fun y hy hy0 => hy hy0
  rw [Measure.map_apply hmeas (.of_discrete)] at h
  exact measure_eq_zero_iff_ae_notMem.1 h

/-- **Markov approximations** (Cover and Thomas, Lemma 16.8.1, first half, (16.187)): for an
ergodic `T`, almost surely `−(1/n) log₂ pₖ(X₀ … Xₙ₋₁) → Hₖ`, where `pₖ` is the `k`-th order
Markov approximation (16.180) and `Hₖ = H(Xₖ | X₀ … Xₖ₋₁)` the conditional entropy, both of the
stationary source of the process `Xᵢ = X ∘ Tⁱ`. The proof is the source's (16.189)–(16.190):
`log pₖ` splits into the first block and a Birkhoff sum of `log p(Xᵢ | Xᵢ₋ₖ … Xᵢ₋₁)`, to which the
ergodic theorem applies. -/
theorem ae_tendsto_neg_logb_markovApprox (hT : Ergodic T P) (hX : Measurable X) (k : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => -(n : ℝ)⁻¹ * Real.logb 2
        ((ofMeasurePreserving hT.toMeasurePreserving hX).markovApprox k
          (fun i => X (T^[i] ω)) n)) atTop
      (𝓝 ((ofMeasurePreserving hT.toMeasurePreserving hX).nextLetterEntropy k)) := by
  have := Fintype.ofFinite α
  set S := ofMeasurePreserving hT.toMeasurePreserving hX
  have hT' := hT.toMeasurePreserving
  set g : Ω → ℝ := fun ω => -Real.logb 2 (S.condProb k (processBlock T X (k + 1) ω))
  have hmeas := measurable_processBlock hT'.measurable hX (k + 1)
  have hg : Integrable g P := by
    have : Integrable (fun x : Fin (k + 1) → α => -Real.logb 2 (S.condProb k x))
        (P.map (processBlock T X (k + 1))) := Integrable.of_finite
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      hmeas.aemeasurable).1 this
  have hint : ∫ ω, g ω ∂P = S.nextLetterEntropy k := by
    rw [← integral_map (f := fun x => -Real.logb 2 (S.condProb k x)) hmeas.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, ← toMeasure_block_ofMeasurePreserving hT' hX,
      PMF.integral_eq_sum]
    simpa only [smul_eq_mul] using S.sum_neg_logb_condProb k
  -- Almost surely, every window of length `k` or `k + 1` has positive probability.
  have hpos : ∀ᵐ ω ∂P, ∀ j m, m ∈ ({k, k + 1} : Set ℕ) →
      S.block m (processBlock T X m (T^[j] ω)) ≠ 0 := by
    refine ae_all_iff.2 fun j => ?_
    have hk := (hT'.iterate j).quasiMeasurePreserving.ae (ae_block_ne_zero hT' hX k)
    have hk1 := (hT'.iterate j).quasiMeasurePreserving.ae (ae_block_ne_zero hT' hX (k + 1))
    filter_upwards [hk, hk1] with ω h h1 m hm
    rcases hm with rfl | rfl
    exacts [h, h1]
  filter_upwards [hpos, Cslib.ForMathlib.Ergodic.ae_tendsto_birkhoffAverage_integral hT hg]
    with ω hω hB
  -- The window of length `k + 1` ending at `i ≥ k` is the block at `T^[i - k] ω`.
  have hwin : ∀ i, k ≤ i → (fun j : Fin (k + 1) => X (T^[i - k + j] ω)) =
      processBlock T X (k + 1) (T^[i - k] ω) :=
    fun i _ => funext fun j => by
      simp only [processBlock, ← Function.iterate_add_apply, add_comm]
  have hcond : ∀ j, S.condProb k (processBlock T X (k + 1) (T^[j] ω)) ≠ 0 := fun j => by
    have h1 := hω j (k + 1) (by simp)
    have h0 := hω j k (by simp)
    rw [condProb, show Fin.init (processBlock T X (k + 1) (T^[j] ω)) =
      processBlock T X k (T^[j] ω) from rfl]
    exact div_ne_zero (ENNReal.toReal_ne_zero.2 ⟨h1, PMF.apply_ne_top _ _⟩)
      (ENNReal.toReal_ne_zero.2 ⟨h0, PMF.apply_ne_top _ _⟩)
  have hfirst : (S.block k fun j => X (T^[j] ω)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨hω 0 k (by simp), PMF.apply_ne_top _ _⟩
  -- Split `−(1/n) log₂ pₖ` into the first block and a Birkhoff sum of `g`.
  have hsplit : ∀ n, k ≤ n →
      -(n : ℝ)⁻¹ * Real.logb 2 (S.markovApprox k (fun i => X (T^[i] ω)) n) =
      -(n : ℝ)⁻¹ * Real.logb 2 (S.block k fun j => X (T^[j] ω)).toReal +
        ((n - k : ℕ) : ℝ) / n * birkhoffAverage ℝ T g (n - k) ω := by
    intro n hn
    have hprod : ∏ i ∈ Finset.Ico k n, S.condProb k (fun j => X (T^[i - k + j] ω)) =
        ∏ j ∈ Finset.range (n - k), S.condProb k (processBlock T X (k + 1) (T^[j] ω)) := by
      rw [Finset.prod_Ico_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hwin (k + j) (Nat.le_add_right k j), Nat.add_sub_cancel_left]
    rw [markovApprox, hprod, Real.logb_mul hfirst (Finset.prod_ne_zero_iff.2 fun j _ => hcond j)]
    simp only [Real.logb]
    rw [Real.log_prod fun j _ => hcond j]
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, g, Real.logb, Finset.sum_div,
      Finset.sum_neg_distrib]
    by_cases hn0 : n = 0
    · subst hn0
      obtain rfl : k = 0 := Nat.le_zero.1 hn
      simp
    by_cases hnk : n - k = 0
    · simp [hnk]
    field_simp
    ring
  -- The two pieces converge to `0` and to `Hₖ`.
  have h1 : Tendsto (fun n : ℕ => -(n : ℝ)⁻¹ * Real.logb 2
      (S.block k fun j => X (T^[j] ω)).toReal) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).neg.mul_const
      (Real.logb 2 (S.block k fun j => X (T^[j] ω)).toReal)
  have hratio : Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 - (k : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (k : ℝ))
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Nat.cast_sub (by omega)]
    field_simp
  have h2 := hratio.mul ((hB.comp (tendsto_sub_atTop_nat k)))
  rw [one_mul, hint] at h2
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (hsplit n hn).symm

end StationarySource

end Cslib.Probability
