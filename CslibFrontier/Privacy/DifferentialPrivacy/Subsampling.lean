/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Privacy.DifferentialPrivacy.Histogram
public import CslibFrontier.Probability.HockeyStickMixture
public import CslibFrontier.Probability.IID.Fintype
public import CslibFrontier.Probability.PMF.ExactCoupling
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.CardEmbedding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Symmetry
import CslibFrontier.Tactic.UniformRelabel

/-!
# Privacy amplification by subsampling

Running an `(ε, δ)`-differentially private mechanism on a random subsample of rate `γ ∈ [0, 1]`
amplifies its privacy parameters to
`(log (1 + γ * (exp ε - 1)), γ * δ)` (`amplifiedEpsilon γ ε`, `ENNReal.ofReal γ * δ`).

This module formalizes exact `(ε, δ)`-DP amplification for both Poisson subsampling and uniform
without-replacement (WOR) subsampling over discrete `PMF` mechanisms, built directly on the
hockey-stick mixture contraction engine in `CslibFrontier.Probability.HockeyStickMixture`:

1. **Amplified privacy budget & mixture lifting:**
   * `amplifiedEpsilon γ ε := Real.log (1 + γ * (Real.exp ε - 1))`, with nonnegativity,
     monotonicity (`amplifiedEpsilon_le`), strict contraction (`amplifiedEpsilon_lt` for
     `γ < 1` and `0 < ε`), upper bound `γ * (exp ε - 1)`, and boundary evaluations at
     `γ = 0, 1` and `ε = 0`.
   * `DifferentiallyPrivate.of_mix` (and `DifferentiallyPrivateWithValidBudget.of_amplified`):
     general lifting from hockey-stick bounds on mixture components to `(ε', γ * δ)`-DP.
2. **Poisson subsampling amplification:**
   * Optional-row Poisson subsampling (`poissonSubsample γ x` on `ι → Option X`, keeping each
     record independently with probability `γ` and masking dropped rows to `none`): exact
     `(log (1 + γ * (exp ε - 1)), γ * δ)`-DP under both add/remove adjacency
     (`OptionAddRemoveAdjacent`, `differentiallyPrivate_poissonSubsample_addRemove`) and
     replacement-plus-add/remove adjacency (`HammingAdjacent`,
     `differentiallyPrivate_poissonSubsample_hamming`, plus restriction to full datasets
     `ι → X` via `some ∘ x` in `differentiallyPrivate_poissonSubsample_full`).
   * Histogram Poisson subsampling (`poissonSubsampleHistogram γ h` on `Histogram X`, thinning
     each bin independently via `binomialPMF (h a) γ`): exact
     `(log (1 + γ * (exp ε - 1)), γ * δ)`-DP under the library's canonical add/remove
     `HistogramAdjacent` (`differentiallyPrivate_poissonSubsampleHistogram`).
3. **Uniform without-replacement (WOR) subsampling (`m` out of `n`):**
   * Ordered WOR subsampling (`worSubsample m hm x` via a uniform injection `Fin m ↪ ι`):
     using the explicit swap coupling (`worSwapCoupling`) between injections avoiding vs.
     hitting a distinguished index `i`, every coupled pair is `HammingAdjacent`, so no
     permutation-invariance assumption on the base mechanism `M : (Fin m → X) → PMF R` is
     needed. This yields exact amplification with rate `γ = m / n` (`worRate m n hm`) under
     replacement `HammingAdjacent` (`differentiallyPrivate_worSubsample`), and exact
     add/remove amplification with rate `m / (n + 1)` comparing `x : ι → X` against
     `Option.elim · v x : Option ι → X` (`hockeyStick_worSubsample_option_le`,
     `hockeyStick_option_worSubsample_le`).
   * Unordered `m`-subset bridge (`worSubsampleSubset`): uniform `m`-subsets
     `{s : Finset ι // s.card = m}` are the pushforward of uniform injections `Fin m ↪ ι`
     (`map_image_uniformOfFintype_emb`), transferring WOR amplification directly to
     histogram-valued mechanisms (`differentiallyPrivate_worSubsampleSubset_histogram`).

## Main definitions

* `Cslib.Privacy.amplifiedEpsilon`: amplified privacy loss `log (1 + γ * (exp ε - 1))`.
* `Cslib.Privacy.OptionAddRemoveAdjacent`: add/remove adjacency on `ι → Option X`.
* `Cslib.Privacy.poissonSubsample`: Poisson subsampling on `ι → Option X`.
* `Cslib.Privacy.binomialPMF`, `Cslib.Privacy.poissonSubsampleHistogram`: independent binomial
  thinning and Poisson subsampling on `Histogram X`.
* `Cslib.Privacy.worRate`, `Cslib.Privacy.worSubsample`, `Cslib.Privacy.worSubsampleSubset`:
  uniform without-replacement subsampling rate and operators.

## Main results

* `Cslib.Privacy.DifferentiallyPrivate.of_mix`: mixture contraction lifting to
  `DifferentiallyPrivate`.
* `Cslib.Privacy.differentiallyPrivate_poissonSubsample_addRemove`,
  `Cslib.Privacy.differentiallyPrivate_poissonSubsample_hamming`,
  `Cslib.Privacy.differentiallyPrivate_poissonSubsample_full`: Poisson subsampling DP amplification
  for optional-row and full datasets.
* `Cslib.Privacy.differentiallyPrivate_poissonSubsampleHistogram`: Poisson subsampling DP
  amplification for `HistogramAdjacent`.
* `Cslib.Privacy.worSwapCoupling`: exact swap coupling between `m`-injections missing vs. hitting
  a fixed coordinate.
* `Cslib.Privacy.differentiallyPrivate_worSubsample`: tight WOR replacement-adjacency
  amplification.
* `Cslib.Privacy.hockeyStick_worSubsample_option_le`,
  `Cslib.Privacy.hockeyStick_option_worSubsample_le`: tight WOR add/remove-adjacency amplification.
* `Cslib.Privacy.differentiallyPrivate_worSubsampleSubset_histogram`: unordered `m`-subset WOR
  amplification for histogram mechanisms.
-/

open scoped ENNReal unitInterval

public section

namespace Cslib.Privacy

open Cslib.Probability.PMF
  (mix mix_apply mix_self mix_bind mix_map hockeyStick hockeyStick_self hockeyStick_mix_le
   hockeyStick_mix_right hockeyStick_right_mix_le hockeyStick_bind_mixture_le_of_le coin coin_apply
   uniformOfFintype uniformOfFinset uniformOfFintype_apply uniformOfFintype_prod_map_fst
   uniformOfFintype_finset_map_val uniformOfFintype_map_eq_uniformOfFinset_of_equiv
   uniformOfFintype_eq_mix_filter IsCoupling eq_uniformOfFintype_of_forall_eq)

section AmplifiedBudget

/-- The privacy loss after subsampling at rate `γ ∈ [0, 1]` from a base privacy loss `ε`:
`log (1 + γ * (exp ε - 1))`. -/
@[expose] noncomputable def amplifiedEpsilon (γ : I) (ε : ℝ) : ℝ :=
  Real.log (1 + (γ : ℝ) * (Real.exp ε - 1))

private theorem one_le_one_add_mul_exp_sub_one (γ : I) {ε : ℝ} (hε : 0 ≤ ε) :
    1 ≤ 1 + (γ : ℝ) * (Real.exp ε - 1) := by
  have h1 : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  linarith [mul_nonneg γ.property.1 h1]

/-- For `0 ≤ ε`, the amplified privacy loss is nonnegative. -/
theorem amplifiedEpsilon_nonneg (γ : I) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ amplifiedEpsilon γ ε :=
  Real.log_nonneg (one_le_one_add_mul_exp_sub_one γ hε)

/-- For `0 ≤ ε`, subsampling never increases the privacy loss: `amplifiedEpsilon γ ε ≤ ε`. -/
theorem amplifiedEpsilon_le (γ : I) {ε : ℝ} (hε : 0 ≤ ε) :
    amplifiedEpsilon γ ε ≤ ε := by
  have h1 : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hpos : 0 < 1 + (γ : ℝ) * (Real.exp ε - 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_one_add_mul_exp_sub_one γ hε)
  calc amplifiedEpsilon γ ε
      ≤ Real.log (Real.exp ε) := by
        refine Real.log_le_log hpos ?_
        nlinarith [γ.property.2]
    _ = ε := Real.log_exp ε

/-- For strict subsampling (`γ < 1`) and positive base privacy loss (`0 < ε`), the amplified
privacy loss is strictly smaller than `ε`. -/
theorem amplifiedEpsilon_lt (γ : I) (hγ : (γ : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    amplifiedEpsilon γ ε < ε := by
  have h1 : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hpos : 0 < 1 + (γ : ℝ) * (Real.exp ε - 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_one_add_mul_exp_sub_one γ hε.le)
  calc amplifiedEpsilon γ ε
      < Real.log (Real.exp ε) := by
        refine Real.log_lt_log hpos ?_
        nlinarith
    _ = ε := Real.log_exp ε

/-- Subsampling at rate `0` yields zero privacy loss. -/
@[simp] theorem amplifiedEpsilon_zero_rate (ε : ℝ) : amplifiedEpsilon 0 ε = 0 := by
  simp [amplifiedEpsilon]

/-- Subsampling at rate `1` leaves the privacy loss unchanged. -/
@[simp] theorem amplifiedEpsilon_one_rate (ε : ℝ) : amplifiedEpsilon 1 ε = ε := by
  simp [amplifiedEpsilon]

/-- Amplifying zero privacy loss yields zero privacy loss. -/
@[simp] theorem amplifiedEpsilon_zero (γ : I) : amplifiedEpsilon γ 0 = 0 := by
  simp [amplifiedEpsilon]

/-- Standard linear-in-`γ` upper bound: `amplifiedEpsilon γ ε ≤ γ * (exp ε - 1)` for `0 ≤ ε`. -/
theorem amplifiedEpsilon_le_mul_exp_sub_one (γ : I) {ε : ℝ} (hε : 0 ≤ ε) :
    amplifiedEpsilon γ ε ≤ (γ : ℝ) * (Real.exp ε - 1) := by
  have hpos : 0 < 1 + (γ : ℝ) * (Real.exp ε - 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_one_add_mul_exp_sub_one γ hε)
  simpa only [amplifiedEpsilon, add_sub_cancel_left] using Real.log_le_sub_one_of_pos hpos

/-- Exponentiating `amplifiedEpsilon γ ε` in `ℝ≥0∞` gives `1 + γ * (exp ε - 1)`. -/
theorem ofReal_exp_amplifiedEpsilon (γ : I) {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal (Real.exp (amplifiedEpsilon γ ε)) =
      1 + ENNReal.ofReal γ * (ENNReal.ofReal (Real.exp ε) - 1) := by
  have hpos : 0 < 1 + (γ : ℝ) * (Real.exp ε - 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_one_add_mul_exp_sub_one γ hε)
  have hsub : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  rw [amplifiedEpsilon, Real.exp_log hpos,
    ENNReal.ofReal_add zero_le_one (mul_nonneg γ.property.1 hsub),
    ENNReal.ofReal_one, ENNReal.ofReal_mul γ.property.1,
    ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]

/-- Two-sided hockey-stick contraction instantiated at `exp (amplifiedEpsilon γ ε)`. -/
theorem hockeyStick_mix_amplified_le {β : Type*} (γ : I) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞}
    {μ₀ μ₁ μ₁' : PMF β}
    (h11' : hockeyStick (ENNReal.ofReal (Real.exp ε)) μ₁ μ₁' ≤ δ)
    (h10 : hockeyStick (ENNReal.ofReal (Real.exp ε)) μ₁ μ₀ ≤ δ) :
    hockeyStick (ENNReal.ofReal (Real.exp (amplifiedEpsilon γ ε)))
        (mix γ μ₁ μ₀) (mix γ μ₁' μ₀) ≤
      ENNReal.ofReal γ * δ := by
  rw [ofReal_exp_amplifiedEpsilon γ hε]
  have hα : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)
  exact (hockeyStick_mix_le hα γ μ₀ μ₁ μ₁').trans
    (mul_le_mul_of_nonneg_left (max_le h11' h10) zero_le)

/-- One-sided add-direction hockey-stick contraction (exact equality) instantiated at
`exp (amplifiedEpsilon γ ε)`. -/
theorem hockeyStick_mix_right_amplified {β : Type*} (γ : I) {ε : ℝ} (hε : 0 ≤ ε)
    (μ₀ μ₁ : PMF β) :
    hockeyStick (ENNReal.ofReal (Real.exp (amplifiedEpsilon γ ε))) (mix γ μ₁ μ₀) μ₀ =
      ENNReal.ofReal γ * hockeyStick (ENNReal.ofReal (Real.exp ε)) μ₁ μ₀ := by
  rw [ofReal_exp_amplifiedEpsilon γ hε]
  exact hockeyStick_mix_right (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)) γ μ₀ μ₁

/-- One-sided remove-direction hockey-stick contraction instantiated at
`exp (amplifiedEpsilon γ ε)`. -/
theorem hockeyStick_right_mix_amplified_le {β : Type*} (γ : I) {ε : ℝ} (hε : 0 ≤ ε)
    (μ₀ μ₁ : PMF β) :
    hockeyStick (ENNReal.ofReal (Real.exp (amplifiedEpsilon γ ε))) μ₀ (mix γ μ₁ μ₀) ≤
      ENNReal.ofReal γ * hockeyStick (ENNReal.ofReal (Real.exp ε)) μ₀ μ₁ := by
  rw [ofReal_exp_amplifiedEpsilon γ hε]
  exact hockeyStick_right_mix_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)) γ μ₀ μ₁

/-- **Mixture lifting to differential privacy**: if every `Adj`-adjacent pair `(x, y)` admits
a shared-base mixture representation `M x = mix γ μ₁ μ₀`, `M y = mix γ μ₁' μ₀` with
`hockeyStick (exp ε) μ₁ μ₁' ≤ δ` and `hockeyStick (exp ε) μ₁ μ₀ ≤ δ`, then `M` is
`(amplifiedEpsilon γ ε, γ * δ)`-differentially private. -/
theorem DifferentiallyPrivate.of_mix {D R : Type*} {Adj : D → D → Prop}
    {M : D → PMF R} {γ : I} {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (h : ∀ ⦃x y⦄, Adj x y → ∃ μ₀ μ₁ μ₁' : PMF R,
      M x = mix γ μ₁ μ₀ ∧ M y = mix γ μ₁' μ₀ ∧
      hockeyStick (ENNReal.ofReal (Real.exp ε)) μ₁ μ₁' ≤ δ ∧
      hockeyStick (ENNReal.ofReal (Real.exp ε)) μ₁ μ₀ ≤ δ) :
    DifferentiallyPrivate Adj M (amplifiedEpsilon γ ε) (ENNReal.ofReal γ * δ) := by
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro x y hxy
  obtain ⟨μ₀, μ₁, μ₁', hx, hy, h11', h10⟩ := h hxy
  rw [hx, hy]
  exact hockeyStick_mix_amplified_le γ hε h11' h10

/-- Valid privacy budgets are preserved under subsampling amplification: if `0 ≤ ε`, `δ < 1`, and
`M` satisfies `(amplifiedEpsilon γ ε, γ * δ)`-DP, then `M` has a valid amplified budget. -/
theorem DifferentiallyPrivateWithValidBudget.of_amplified {D R : Type*} {Adj : D → D → Prop}
    {M : D → PMF R} {γ : I} {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε) (hδ : δ < 1)
    (hM : DifferentiallyPrivate Adj M (amplifiedEpsilon γ ε) (ENNReal.ofReal γ * δ)) :
    DifferentiallyPrivateWithValidBudget Adj M (amplifiedEpsilon γ ε) (ENNReal.ofReal γ * δ) where
  epsilon_nonneg := amplifiedEpsilon_nonneg γ hε
  delta_lt_one :=
    (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr γ.property.2)).trans_lt hδ
  privateAtBudget := hM

end AmplifiedBudget

section PoissonOption

variable {ι X R : Type*}

/-- Add/remove adjacency on optional-row datasets `ι → Option X`: two datasets agree on all but at
most one index, and at any index where they differ one of the two rows is `none`. -/
@[expose] def OptionAddRemoveAdjacent (x y : ι → Option X) : Prop :=
  HammingAdjacent x y ∧ ∀ i, x i ≠ y i → x i = none ∨ y i = none

@[refl] theorem OptionAddRemoveAdjacent.refl (x : ι → Option X) : OptionAddRemoveAdjacent x x :=
  ⟨HammingAdjacent.refl x, fun _ h => absurd rfl h⟩

theorem OptionAddRemoveAdjacent.symm {x y : ι → Option X} (h : OptionAddRemoveAdjacent x y) :
    OptionAddRemoveAdjacent y x :=
  ⟨h.1.symm, fun i hi => (h.2 i (Ne.symm hi)).symm⟩

/-- Clearing one row to `none` yields an `OptionAddRemoveAdjacent` dataset. -/
theorem optionAddRemoveAdjacent_update_none [DecidableEq ι] (x : ι → Option X) (i : ι) :
    OptionAddRemoveAdjacent x (Function.update x i none) := by
  refine ⟨hammingAdjacent_update x i none, fun j hj => ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · exact Or.inr (Function.update_self j none x)
  · exact absurd (Function.update_of_ne hji none x).symm hj

/-- Poisson subsampling on optional-row datasets `ι → Option X`: each index `i : ι` is kept
independently with probability `γ` and masked to `none` with probability `1 - γ`. -/
@[expose] noncomputable def poissonSubsample [Fintype ι] (γ : I) (x : ι → Option X) :
    PMF (ι → Option X) :=
  (Probability.PMF.pi fun _ : ι => coin γ).map fun keep i => if keep i then x i else none

private theorem pi_coin_eq_pure [Fintype ι] {γ : I} {b : Bool} (hcoin : coin γ = PMF.pure b) :
    Probability.PMF.pi (fun _ : ι => coin γ) = PMF.pure (fun _ : ι => b) := by
  ext keep
  rw [Probability.PMF.pi_apply, PMF.pure_apply]
  by_cases h : keep = fun _ => b
  · subst h; simp [hcoin]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hcoin, hi])

/-- Poisson subsampling at rate `0` deterministically outputs the all-`none` dataset. -/
theorem poissonSubsample_zero [Fintype ι] (x : ι → Option X) :
    poissonSubsample 0 x = PMF.pure (fun _ => none) := by
  have hcoin : coin 0 = PMF.pure false := by ext b; cases b <;> simp [coin_apply]
  rw [poissonSubsample, pi_coin_eq_pure hcoin, PMF.pure_map]
  simp

/-- Poisson subsampling at rate `1` deterministically returns the original dataset. -/
theorem poissonSubsample_one [Fintype ι] (x : ι → Option X) :
    poissonSubsample 1 x = PMF.pure x := by
  have hcoin : coin 1 = PMF.pure true := by ext b; cases b <;> simp [coin_apply]
  rw [poissonSubsample, pi_coin_eq_pure hcoin, PMF.pure_map]
  simp

/-- Peeling coordinate `i` out of `poissonSubsample γ x` expresses it as a `γ`-mixture of inserting
`x i` at coordinate `i` into a subsample of `Function.update x i none` and keeping coordinate `i`
absent. -/
theorem poissonSubsample_eq_mix [Fintype ι] [DecidableEq ι] (γ : I) (x : ι → Option X) (i : ι) :
    poissonSubsample γ x =
      mix γ
        ((poissonSubsample γ (Function.update x i none)).map fun r => Function.update r i (x i))
        (poissonSubsample γ (Function.update x i none)) := by
  let mask (y : ι → Option X) (keep : ι → Bool) : ι → Option X :=
    fun j => if keep j then y j else none
  have hmask_const (b : Bool) :
      (Probability.PMF.pi (Function.update (fun _ : ι => coin γ) i (PMF.pure b))).map
          (mask (Function.update x i none)) =
        poissonSubsample γ (Function.update x i none) := by
    let f (j : ι) : Bool → Bool := if j = i then fun _ => b else id
    have hpush :
        (Probability.PMF.pi fun _ : ι => coin γ).map (fun keep j => f j (keep j)) =
          Probability.PMF.pi (Function.update (fun _ : ι => coin γ) i (PMF.pure b)) := by
      rw [← Probability.PMF.pi_map]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, show f j = fun _ => b from ite_eq_left rfl]
        exact PMF.map_const (coin γ) b
      · rw [Function.update_of_ne hj, show f j = id from ite_eq_right hj]
        exact PMF.map_id (coin γ)
    rw [← hpush, PMF.map_comp, poissonSubsample]
    congr 1
    funext keep j
    by_cases hj : j = i
    · subst hj; simp [mask]
    · simp [mask, f, hj]
  rw [poissonSubsample, ← Probability.PMF.pi_bind_update (fun _ : ι => coin γ) i, PMF.map_bind, mix]
  congr 1 with b : 1
  cases b
  · rw [ite_eq_right Bool.false_ne_true, ← hmask_const false]
    refine Probability.PMF.map_congr_on_support _ _ _ fun keep hkeep => ?_
    have hki : keep i = false := by
      have h := (Probability.PMF.mem_support_pi_iff _ _).mp hkeep i
      simpa only [Function.update_self, PMF.mem_support_pure_iff] using h
    funext j
    by_cases hj : j = i
    · subst hj; simp [mask, hki]
    · simp [mask, hj]
  · rw [ite_eq_left rfl, ← hmask_const true, PMF.map_comp]
    refine Probability.PMF.map_congr_on_support _ _ _ fun keep hkeep => ?_
    have hki : keep i = true := by
      have h := (Probability.PMF.mem_support_pi_iff _ _).mp hkeep i
      simpa only [Function.update_self, PMF.mem_support_pure_iff] using h
    funext j
    by_cases hj : j = i
    · subst hj; simp [mask, hki]
    · simp [mask, hj]

/-- Every output in the support of `poissonSubsample γ (Function.update x i none)` has `none` at
coordinate `i`. -/
theorem mem_support_poissonSubsample_update_none [Fintype ι] [DecidableEq ι] (γ : I)
    (x : ι → Option X) (i : ι) {r : ι → Option X}
    (hr : r ∈ (poissonSubsample γ (Function.update x i none)).support) : r i = none := by
  rw [poissonSubsample, PMF.mem_support_map_iff] at hr
  obtain ⟨keep, -, rfl⟩ := hr
  simp

/-- **Poisson subsampling amplification (add/remove adjacency)**: if `M` is `(ε, δ)`-DP under
`OptionAddRemoveAdjacent` with `0 ≤ ε`, then running `M` on a rate-`γ` Poisson subsample is
`(log (1 + γ * (exp ε - 1)), γ * δ)`-DP under `OptionAddRemoveAdjacent`. -/
theorem differentiallyPrivate_poissonSubsample_addRemove [Fintype ι]
    {M : (ι → Option X) → PMF R} {ε : ℝ} {δ : ℝ≥0∞} (γ : I) (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate OptionAddRemoveAdjacent M ε δ) :
    DifferentiallyPrivate OptionAddRemoveAdjacent
      (fun x => (poissonSubsample γ x).bind M)
      (amplifiedEpsilon γ ε) (ENNReal.ofReal γ * δ) := by
  classical
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro x y hxy
  by_cases heq : x = y
  · subst heq
    rw [hockeyStick_self
      (ENNReal.one_le_ofReal.mpr (Real.one_le_exp (amplifiedEpsilon_nonneg γ hε)))]
    exact zero_le
  obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
  have hupd_eq : Function.update x i none = Function.update y i none := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hxy.1.eq_of_ne hi hj]
  set base := poissonSubsample γ (Function.update x i none)
  have hbase_y : poissonSubsample γ (Function.update y i none) = base := by
    dsimp only [base]; rw [hupd_eq]
  have hsub_add (z : ι → Option X) :
      (poissonSubsample γ z).bind M =
        mix γ ((poissonSubsample γ (Function.update z i none)).bind fun r =>
            M (Function.update r i (z i)))
          ((poissonSubsample γ (Function.update z i none)).bind M) := by
    rw [poissonSubsample_eq_mix γ z i, mix_bind, PMF.bind_map]
    rfl
  rcases hxy.2 i hi with hxi | hyi
  · have hx_eq : Function.update x i none = x := Function.update_eq_self_iff.mpr hxi.symm
    rw [hsub_add y, hbase_y, show poissonSubsample γ x = base by dsimp only [base]; rw [hx_eq]]
    refine (hockeyStick_right_mix_amplified_le γ hε _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine hockeyStick_bind_mixture_le_of_le _ base _ _ fun r hr => ?_
    have hri : r i = none := mem_support_poissonSubsample_update_none γ x i hr
    have hadj : OptionAddRemoveAdjacent r (Function.update r i (y i)) := by
      refine ⟨hammingAdjacent_update r i (y i), fun j hj => ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · exact Or.inl hri
      · exact absurd (Function.update_of_ne hji _ _).symm hj
    exact DifferentiallyPrivate.iff_hockeyStick_le.mp hM hadj
  · have hy_eq : Function.update y i none = y := Function.update_eq_self_iff.mpr hyi.symm
    rw [hsub_add x, show poissonSubsample γ y = base by dsimp only [base]; rw [hupd_eq, hy_eq],
      hockeyStick_mix_right_amplified γ hε]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine hockeyStick_bind_mixture_le_of_le _ base _ _ fun r hr => ?_
    have hri : r i = none := mem_support_poissonSubsample_update_none γ x i hr
    have hadj : OptionAddRemoveAdjacent (Function.update r i (x i)) r := by
      refine ⟨(hammingAdjacent_update r i (x i)).symm, fun j hj => ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · exact Or.inr hri
      · exact absurd (Function.update_of_ne hji _ _) hj
    exact DifferentiallyPrivate.iff_hockeyStick_le.mp hM hadj

/-- Pure-DP specialization of `differentiallyPrivate_poissonSubsample_addRemove`. -/
theorem differentiallyPrivate_poissonSubsample_addRemove_of_pure [Fintype ι]
    {M : (ι → Option X) → PMF R} {ε : ℝ} (γ : I) (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate OptionAddRemoveAdjacent M ε 0) :
    DifferentiallyPrivate OptionAddRemoveAdjacent
      (fun x => (poissonSubsample γ x).bind M) (amplifiedEpsilon γ ε) 0 := by
  simpa only [mul_zero] using differentiallyPrivate_poissonSubsample_addRemove γ hε hM

/-- **Poisson subsampling amplification (Hamming replacement-plus-add/remove adjacency)**: if `M`
is `(ε, δ)`-DP under `HammingAdjacent` on `ι → Option X` with `0 ≤ ε`, then running `M` on a
rate-`γ` Poisson subsample is `(log (1 + γ * (exp ε - 1)), γ * δ)`-DP under `HammingAdjacent`. -/
theorem differentiallyPrivate_poissonSubsample_hamming [Fintype ι]
    {M : (ι → Option X) → PMF R} {ε : ℝ} {δ : ℝ≥0∞} (γ : I) (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) :
    DifferentiallyPrivate HammingAdjacent
      (fun x => (poissonSubsample γ x).bind M)
      (amplifiedEpsilon γ ε) (ENNReal.ofReal γ * δ) := by
  classical
  refine DifferentiallyPrivate.of_mix hε fun x y hxy => ?_
  by_cases heq : x = y
  · subst heq
    refine ⟨(poissonSubsample γ x).bind M, (poissonSubsample γ x).bind M,
      (poissonSubsample γ x).bind M, (mix_self γ _).symm, (mix_self γ _).symm, ?_, ?_⟩ <;>
      simp [hockeyStick_self (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε))]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
  have hupd_eq : Function.update x i none = Function.update y i none := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hxy.eq_of_ne hi hj]
  set base := poissonSubsample γ (Function.update x i none)
  refine ⟨base.bind M,
    base.bind (fun r => M (Function.update r i (x i))),
    base.bind (fun r => M (Function.update r i (y i))), ?_, ?_, ?_, ?_⟩
  · rw [poissonSubsample_eq_mix γ x i, mix_bind, PMF.bind_map]; rfl
  · rw [poissonSubsample_eq_mix γ y i, ← hupd_eq, mix_bind, PMF.bind_map]; rfl
  · refine hockeyStick_bind_mixture_le_of_le _ base _ _ fun r _ => ?_
    refine DifferentiallyPrivate.iff_hockeyStick_le.mp hM ?_
    have h1 : Function.update (Function.update r i (x i)) i (y i) = Function.update r i (y i) :=
      Function.update_idem (f := r) ..
    rw [← h1]
    exact hammingAdjacent_update _ i (y i)
  · refine hockeyStick_bind_mixture_le_of_le _ base _ _ fun r _ => ?_
    exact DifferentiallyPrivate.iff_hockeyStick_le.mp hM (hammingAdjacent_update r i (x i)).symm

/-- Pure-DP specialization of `differentiallyPrivate_poissonSubsample_hamming`. -/
theorem differentiallyPrivate_poissonSubsample_hamming_of_pure [Fintype ι]
    {M : (ι → Option X) → PMF R} {ε : ℝ} (γ : I) (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HammingAdjacent M ε 0) :
    DifferentiallyPrivate HammingAdjacent
      (fun x => (poissonSubsample γ x).bind M) (amplifiedEpsilon γ ε) 0 := by
  simpa only [mul_zero] using differentiallyPrivate_poissonSubsample_hamming γ hε hM

/-- **Poisson subsampling amplification on full datasets (`ι → X`)**: embedding `x : ι → X` as
`some ∘ x : ι → Option X` and running an `(ε, δ)`-DP mechanism under `HammingAdjacent` on
`ι → Option X` gives `(log (1 + γ * (exp ε - 1)), γ * δ)`-DP under `HammingAdjacent` on
`ι → X`. -/
theorem differentiallyPrivate_poissonSubsample_full [Fintype ι]
    {M : (ι → Option X) → PMF R} {ε : ℝ} {δ : ℝ≥0∞} (γ : I) (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) :
    DifferentiallyPrivate HammingAdjacent
      (fun x : ι → X => (poissonSubsample γ (some ∘ x)).bind M)
      (amplifiedEpsilon γ ε) (ENNReal.ofReal γ * δ) :=
  (differentiallyPrivate_poissonSubsample_hamming γ hε hM).comp (fun x => some ∘ x)
    fun _ _ hxy _ hi _ hj => hxy (fun h => hi (congrArg some h)) (fun h => hj (congrArg some h))

end PoissonOption

section PoissonHistogram

variable {X R : Type*}

/-- Binomial distribution `Binomial(n, γ)` on `ℕ` as the count of `true` outcomes among `n`
independent `coin γ` flips. -/
@[expose] noncomputable def binomialPMF (n : ℕ) (γ : I) : PMF ℕ :=
  (Probability.PMF.iid (coin γ) n).map fun v => (Finset.univ.filter fun i => v i = true).card

@[simp] theorem binomialPMF_zero (γ : I) : binomialPMF 0 γ = PMF.pure 0 := by
  simp [binomialPMF, Probability.PMF.iid]

/-- Pascal-step mixture identity: `Binomial(n + 1, γ)` is the `γ`-mixture of
`Binomial(n, γ) + 1` and `Binomial(n, γ)`. -/
theorem binomialPMF_succ (n : ℕ) (γ : I) :
    binomialPMF (n + 1) γ = mix γ ((binomialPMF n γ).map (· + 1)) (binomialPMF n γ) := by
  rw [binomialPMF, Probability.PMF.iid, Probability.PMF.monad_bind_eq_bind, PMF.map_bind, mix]
  congr 1 with b : 1
  rw [PMF.map_comp]
  cases b
  · rw [ite_eq_right Bool.false_ne_true, binomialPMF]
    congr 1
    funext v
    change (Finset.univ.filter fun i : Fin (n + 1) =>
        Fin.cons (α := fun _ => Bool) false v i = true).card =
      (Finset.univ.filter fun i : Fin n => v i = true).card
    refine Finset.card_bij (fun i hi => i.pred fun h0 => by
        simp [h0] at hi) ?_ (fun _ _ _ _ h => Fin.pred_inj.mp h) ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hi0 : i ≠ 0 := by rintro rfl; simp at hi
      rwa [← Fin.cons_succ (α := fun _ => Bool) false v (i.pred hi0), Fin.succ_pred]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨j.succ, by simp [hj], Fin.pred_succ j⟩
  · rw [ite_eq_left rfl, binomialPMF, PMF.map_comp]
    congr 1
    funext v
    change (Finset.univ.filter fun i : Fin (n + 1) =>
        Fin.cons (α := fun _ => Bool) true v i = true).card =
      (Finset.univ.filter fun i : Fin n => v i = true).card + 1
    have h0 : (0 : Fin (n + 1)) ∈ Finset.univ.filter fun i : Fin (n + 1) =>
        Fin.cons (α := fun _ => Bool) true v i = true := by simp
    rw [← Finset.card_erase_add_one h0]
    congr 1
    refine Finset.card_bij (fun i hi => i.pred (Finset.mem_erase.mp hi).1) ?_
      (fun _ _ _ _ h => Fin.pred_inj.mp h) ?_
    · intro i hi
      have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
      have hmem := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← Fin.cons_succ (α := fun _ => Bool) true v (i.pred hne), Fin.succ_pred]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, by simp [hj]⟩, Fin.pred_succ j⟩

theorem binomialPMF_zero_rate (n : ℕ) : binomialPMF n 0 = PMF.pure 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [binomialPMF_succ, ih]

theorem binomialPMF_one_rate (n : ℕ) : binomialPMF n 1 = PMF.pure n := by
  induction n with
  | zero => simp
  | succ n ih => simp [binomialPMF_succ, ih]

/-- Poisson subsampling on histograms `Histogram X`: each bin count `h a` is independently thinned
via `binomialPMF (h a) γ`. -/
@[expose] noncomputable def poissonSubsampleHistogram [Fintype X] (γ : I) (h : Histogram X) :
    PMF (Histogram X) :=
  Probability.PMF.piFintype fun a => binomialPMF (h a) γ

theorem poissonSubsampleHistogram_zero [Fintype X] (h : Histogram X) :
    poissonSubsampleHistogram 0 h = PMF.pure 0 := by
  ext s
  rw [poissonSubsampleHistogram, Probability.PMF.piFintype_apply, PMF.pure_apply]
  by_cases hs : s = 0
  · subst hs; simp [binomialPMF_zero_rate]
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hs
    rw [ite_eq_right hs]
    exact Finset.prod_eq_zero (Finset.mem_univ a)
      (by simp [binomialPMF_zero_rate, show s a ≠ 0 from ha])

theorem poissonSubsampleHistogram_one [Fintype X] (h : Histogram X) :
    poissonSubsampleHistogram 1 h = PMF.pure h := by
  ext s
  rw [poissonSubsampleHistogram, Probability.PMF.piFintype_apply, PMF.pure_apply]
  by_cases hs : s = h
  · subst hs; simp [binomialPMF_one_rate]
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hs
    rw [ite_eq_right hs]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [binomialPMF_one_rate, ha])

private theorem piFintype_update_mix {E α : Type*} [Fintype E] [DecidableEq E]
    (μ : E → PMF α) (e : E) (γ : I) (p q : PMF α) :
    Probability.PMF.piFintype (Function.update μ e (mix γ p q)) =
      mix γ (Probability.PMF.piFintype (Function.update μ e p))
        (Probability.PMF.piFintype (Function.update μ e q)) := by
  ext w
  rw [mix_apply]
  simp only [Probability.PMF.piFintype_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
  have hrest (ν : PMF α) :
      ∏ x ∈ Finset.univ.erase e, Function.update μ e ν x (w x) =
        ∏ x ∈ Finset.univ.erase e, μ x (w x) :=
    Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
  rw [Function.update_self, Function.update_self, Function.update_self, mix_apply,
    hrest, hrest, hrest]
  ring

private theorem piFintype_update_map_succ {E : Type*} [Fintype E] [DecidableEq E]
    (μ : E → PMF ℕ) (e : E) :
    Probability.PMF.piFintype (Function.update μ e ((μ e).map (· + 1))) =
      (Probability.PMF.piFintype μ).map fun s => Function.update s e (s e + 1) := by
  ext s
  rw [Probability.PMF.piFintype_apply, PMF.map_apply]
  rcases Nat.eq_zero_or_pos (s e) with h0 | hpos
  · have hzero : ((μ e).map (· + 1)) (s e) = 0 := by
      rw [h0, PMF.map_apply, tsum_eq_zero_iff]
      intro n
      simp
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (by rw [Function.update_self]; exact hzero)]
    symm
    rw [tsum_eq_zero_iff]
    intro t
    refine ite_eq_right fun h => ?_
    have := congrFun h e
    simp [h0] at this
  · set t₀ : E → ℕ := Function.update s e (s e - 1)
    have ht₀ : Function.update t₀ e (t₀ e + 1) = s := by
      funext x
      by_cases hx : x = e
      · subst hx; simp only [t₀, Function.update_self]; omega
      · simp [t₀, hx]
    rw [tsum_eq_single t₀]
    · rw [ite_eq_left ht₀.symm, Probability.PMF.piFintype_apply,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ e), Function.update_self]
      have hrest :
          ∏ x ∈ Finset.univ.erase e, Function.update μ e ((μ e).map (· + 1)) x (s x) =
            ∏ x ∈ Finset.univ.erase e, μ x (t₀ x) :=
        Finset.prod_congr rfl fun x hx => by
          have hxe := (Finset.mem_erase.mp hx).1
          simp [t₀, hxe]
      rw [hrest]
      congr 1
      rw [PMF.map_apply, tsum_eq_single (s e - 1)]
      · simp only [t₀, Function.update_self, Nat.sub_add_cancel hpos, ↓reduceIte]
      · intro n hn
        exact ite_eq_right fun h => hn (by omega)
    · intro t ht
      refine ite_eq_right fun h => ht ?_
      funext x
      by_cases hx : x = e
      · subst hx
        have := congrFun h x
        simp only [t₀, Function.update_self] at this ⊢
        omega
      · have := congrFun h x
        simpa [t₀, hx] using this.symm

/-- Adding one record of type `a` to a histogram turns `poissonSubsampleHistogram` into a
`γ`-mixture of incrementing bin `a` by `1` and leaving the subsampled histogram unchanged. -/
theorem poissonSubsampleHistogram_update_succ [Fintype X] [DecidableEq X] (γ : I)
    (h : Histogram X) (a : X) :
    poissonSubsampleHistogram γ (Function.update h a (h a + 1)) =
      mix γ ((poissonSubsampleHistogram γ h).map fun s => Function.update s a (s a + 1))
        (poissonSubsampleHistogram γ h) := by
  let μ : X → PMF ℕ := fun b => binomialPMF (h b) γ
  have hfun : (fun b => binomialPMF (Function.update h a (h a + 1) b) γ) =
      Function.update μ a (mix γ ((μ a).map (· + 1)) (μ a)) := by
    funext b
    by_cases hb : b = a
    · subst hb; simp [μ, binomialPMF_succ]
    · simp [μ, hb]
  have hμ_self : Function.update μ a (μ a) = μ := Function.update_eq_self a μ
  rw [poissonSubsampleHistogram, hfun, piFintype_update_mix, piFintype_update_map_succ, hμ_self]
  rfl

/-- **Poisson subsampling amplification for histograms (`HistogramAdjacent`)**: if `M` is
`(ε, δ)`-DP under `HistogramAdjacent` with `0 ≤ ε`, then running `M` on a rate-`γ` Poisson
subsample of the histogram is `(log (1 + γ * (exp ε - 1)), γ * δ)`-DP under
`HistogramAdjacent`. -/
theorem differentiallyPrivate_poissonSubsampleHistogram [Fintype X]
    {M : Histogram X → PMF R} {ε : ℝ} {δ : ℝ≥0∞} (γ : I) (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HistogramAdjacent M ε δ) :
    DifferentiallyPrivate HistogramAdjacent
      (fun h => (poissonSubsampleHistogram γ h).bind M)
      (amplifiedEpsilon γ ε) (ENNReal.ofReal γ * δ) := by
  classical
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro h₁ h₂ h12
  by_cases heq : h₁ = h₂
  · subst heq
    rw [hockeyStick_self
      (ENNReal.one_le_ofReal.mpr (Real.one_le_exp (amplifiedEpsilon_nonneg γ hε)))]
    exact zero_le
  obtain ⟨a, ha⟩ := Function.ne_iff.mp heq
  have hdist1 : Nat.dist (h₁ a) (h₂ a) = 1 ∧ ∀ b ≠ a, h₁ b = h₂ b := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun b => Nat.dist (h₁ b) (h₂ b))
      (Finset.mem_univ a)
    have hpos : 0 < Nat.dist (h₁ a) (h₂ a) :=
      Nat.pos_of_ne_zero fun h => ha (Nat.eq_of_dist_eq_zero h)
    have hle : histogramL1Dist h₁ h₂ ≤ 1 := h12
    rw [histogramL1Dist, ← hsplit] at hle
    refine ⟨by omega, fun b hb => ?_⟩
    have hsum0 : ∑ c ∈ Finset.univ.erase a, Nat.dist (h₁ c) (h₂ c) = 0 := by omega
    exact Nat.eq_of_dist_eq_zero
      (Finset.sum_eq_zero_iff.mp hsum0 b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩))
  have hadj_succ (s : Histogram X) : HistogramAdjacent (Function.update s a (s a + 1)) s := by
    rw [HistogramAdjacent, histogramL1Dist, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      Function.update_self]
    have h1 : Nat.dist (s a + 1) (s a) = 1 := by unfold Nat.dist; omega
    have h0 : ∑ b ∈ Finset.univ.erase a, Nat.dist (Function.update s a (s a + 1) b) (s b) = 0 :=
      Finset.sum_eq_zero fun b hb => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hb).1, Nat.dist_self]
    omega
  have hcases : h₁ a = h₂ a + 1 ∨ h₂ a = h₁ a + 1 := by
    have := hdist1.1; unfold Nat.dist at this; omega
  rcases hcases with hadd | hrem
  · have hh1 : h₁ = Function.update h₂ a (h₂ a + 1) := by
      funext b; by_cases hb : b = a
      · subst hb; simp [hadd]
      · simp [hb, hdist1.2 b hb]
    rw [hh1, poissonSubsampleHistogram_update_succ, mix_bind, PMF.bind_map,
      hockeyStick_mix_right_amplified γ hε]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    exact hockeyStick_bind_mixture_le_of_le _ (poissonSubsampleHistogram γ h₂) _ _ fun s _ =>
      DifferentiallyPrivate.iff_hockeyStick_le.mp hM (hadj_succ s)
  · have hh2 : h₂ = Function.update h₁ a (h₁ a + 1) := by
      funext b; by_cases hb : b = a
      · subst hb; simp [hrem]
      · simp [hb, (hdist1.2 b hb).symm]
    rw [hh2, poissonSubsampleHistogram_update_succ, mix_bind, PMF.bind_map]
    refine (hockeyStick_right_mix_amplified_le γ hε _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    exact hockeyStick_bind_mixture_le_of_le _ (poissonSubsampleHistogram γ h₁) _ _ fun s _ =>
      DifferentiallyPrivate.iff_hockeyStick_le.mp hM (hadj_succ s).symm

/-- Pure-DP specialization of `differentiallyPrivate_poissonSubsampleHistogram`. -/
theorem differentiallyPrivate_poissonSubsampleHistogram_of_pure [Fintype X]
    {M : Histogram X → PMF R} {ε : ℝ} (γ : I) (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HistogramAdjacent M ε 0) :
    DifferentiallyPrivate HistogramAdjacent
      (fun h => (poissonSubsampleHistogram γ h).bind M) (amplifiedEpsilon γ ε) 0 := by
  simpa only [mul_zero] using differentiallyPrivate_poissonSubsampleHistogram γ hε hM

end PoissonHistogram

section WORSubsampling

variable {ι X R : Type*}

/-- Subsampling rate `m / n ∈ [0, 1]` for sampling `m` records without replacement out of `n`. -/
@[expose] noncomputable def worRate (m n : ℕ) (hmn : m ≤ n) : I :=
  ⟨(m : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n), by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Nat.le_zero.mp hmn]
    · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hmn)⟩

@[simp] theorem worRate_coe (m n : ℕ) (hmn : m ≤ n) :
    (worRate m n hmn : ℝ) = (m : ℝ) / (n : ℝ) := rfl

@[simp] theorem worRate_zero (n : ℕ) : worRate 0 n (Nat.zero_le n) = 0 := by
  ext; simp

theorem worRate_self {n : ℕ} (hn : 0 < n) : worRate n n le_rfl = 1 := by
  ext
  change (n : ℝ) / (n : ℝ) = 1
  exact div_self (Nat.cast_pos (α := ℝ).mpr hn).ne'

theorem worRate_lt_one {m n : ℕ} (hmn : m < n) : (worRate m n hmn.le : ℝ) < 1 := by
  rw [worRate_coe, div_lt_one (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le m) hmn))]
  exact Nat.cast_lt.mpr hmn

/-- Existence of an injection `Fin m ↪ ι` whenever `m ≤ |ι|`. -/
theorem nonempty_fin_embedding [Fintype ι] {m : ℕ} (hm : m ≤ Fintype.card ι) :
    Nonempty (Fin m ↪ ι) :=
  ⟨(Fin.castLEEmb hm).trans (Fintype.equivFin ι).symm.toEmbedding⟩

open Classical in
/-- Uniform without-replacement (WOR) subsampling of `m` ordered records from a dataset
`x : ι → X` (with `m ≤ |ι|`): sample a uniform injection `f : Fin m ↪ ι` and return `x ∘ f`. -/
@[expose] noncomputable def worSubsample [Fintype ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (x : ι → X) : PMF (Fin m → X) :=
  letI : Nonempty (Fin m ↪ ι) := nonempty_fin_embedding hm
  (uniformOfFintype (Fin m ↪ ι)).map fun (f : Fin m ↪ ι) => x ∘ ⇑f

/-- WOR subsampling `0` records deterministically returns the empty tuple `Fin.elim0`. -/
theorem worSubsample_zero [Fintype ι] (x : ι → X) :
    worSubsample 0 (Nat.zero_le _) x = PMF.pure Fin.elim0 := by
  classical
  rw [worSubsample]
  have hconst : (fun (f : Fin 0 ↪ ι) => x ∘ ⇑f) = fun _ => Fin.elim0 :=
    funext fun _ => funext fun i => i.elim0
  rw [hconst]
  exact PMF.map_const _ _

section SwapCoupling

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Replace position `k` of an injection `f : Fin m ↪ ι` by an element `j` outside its range. -/
private def replaceEmbAt {m : ℕ} (f : Fin m ↪ ι) (j : ι) (hj : ¬ ∃ t : Fin m, f t = j)
    (k : Fin m) : Fin m ↪ ι where
  toFun t := if t = k then j else f t
  inj' t₁ t₂ h := by
    by_cases h1 : t₁ = k <;> by_cases h2 : t₂ = k
    · exact h1.trans h2.symm
    · simp only [h1, h2, ↓reduceIte] at h; exact absurd ⟨t₂, h.symm⟩ hj
    · simp only [h1, h2, ↓reduceIte] at h; exact absurd ⟨t₁, h⟩ hj
    · simp only [h1, h2, ↓reduceIte] at h; exact f.injective h

omit [Fintype ι] [DecidableEq ι] in
private theorem replaceEmbAt_apply {m : ℕ} (f : Fin m ↪ ι) (j : ι)
    (hj : ¬ ∃ t : Fin m, f t = j) (k t : Fin m) :
    replaceEmbAt f j hj k t = if t = k then j else f t := rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem replaceEmbAt_hammingAdjacent {m : ℕ} (f : Fin m ↪ ι) (j : ι)
    (hj : ¬ ∃ t : Fin m, f t = j) (k : Fin m) :
    HammingAdjacent (⇑f) (⇑(replaceEmbAt f j hj k)) := by
  intro t₁ ht₁ t₂ ht₂
  have h1 : t₁ = k := by_contra fun h => ht₁ (by simp [replaceEmbAt_apply, h])
  have h2 : t₂ = k := by_contra fun h => ht₂ (by simp [replaceEmbAt_apply, h])
  exact h1.trans h2.symm

private theorem card_embWithout_eq {m : ℕ} (i : ι) :
    ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i).card =
      (Fintype.card ι - 1).descFactorial m := by
  have heq : {f : Fin m ↪ ι // ¬ ∃ t : Fin m, f t = i} ≃ (Fin m ↪ {j : ι // j ≠ i}) :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨fun t => ⟨f t, fun h => hf ⟨t, h⟩⟩,
          fun _ _ h => f.injective (congrArg Subtype.val h)⟩
      invFun := fun g =>
        ⟨g.trans (Function.Embedding.subtype _), fun ⟨t, ht⟩ => (g t).property ht⟩
      left_inv := fun ⟨_, _⟩ => by ext t; rfl
      right_inv := fun _ => by ext t; rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr heq, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private theorem card_emb_partition_mul {m : ℕ} (hm : m ≤ Fintype.card ι) (i : ι) :
    ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i).card *
        Fintype.card ι =
        (Fintype.card ι - m) * Fintype.card (Fin m ↪ ι) ∧
      ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i).card *
        Fintype.card ι =
        m * Fintype.card (Fin m ↪ ι) := by
  set n := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨i⟩
  have htot : Fintype.card (Fin m ↪ ι) = n.descFactorial m := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
  have hdesc : (n - 1).descFactorial m * n = (n - m) * n.descFactorial m := by
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    rw [hn', Nat.succ_sub_one]
    have hmul_desc : ∀ k, (n' + 1) * n'.descFactorial k = (n' + 1).descFactorial (k + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc (n' + 1) * n'.descFactorial (k + 1)
            = (n' - k) * ((n' + 1) * n'.descFactorial k) := by rw [Nat.descFactorial_succ]; ring
          _ = (n' + 1 - (k + 1)) * (n' + 1).descFactorial (k + 1) := by
              rw [ih]; congr 1; omega
          _ = (n' + 1).descFactorial (k + 2) := (Nat.descFactorial_succ _ _).symm
    have h1 := hmul_desc m
    have h2 := Nat.descFactorial_succ (n' + 1) m
    linarith
  have hA :
      ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i).card * n =
        (n - m) * Fintype.card (Fin m ↪ ι) := by
    rw [card_embWithout_eq, htot, hdesc]
  have hsum :
      ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i).card +
        ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i).card =
      Fintype.card (Fin m ↪ ι) := by
    simpa only [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m ↪ ι)))
        (fun f => ∃ t : Fin m, f t = i)
  refine ⟨hA, ?_⟩
  have hmul := congrArg (· * n) hsum
  have htot_mul : m * Fintype.card (Fin m ↪ ι) + (n - m) * Fintype.card (Fin m ↪ ι) =
      Fintype.card (Fin m ↪ ι) * n := by
    rw [← add_mul, Nat.add_sub_of_le hm, mul_comm]
  rw [add_mul, hA] at hmul
  omega

/-- For `m < |ι|`, there exists an injection `Fin m ↪ ι` avoiding `i`. -/
theorem embWithout_nonempty {m : ℕ} (hm_lt : m < Fintype.card ι) (i : ι) :
    ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i).Nonempty := by
  rw [← Finset.card_pos, card_embWithout_eq]
  exact Nat.descFactorial_pos.mpr (by omega)

/-- For `0 < m ≤ |ι|`, there exists an injection `Fin m ↪ ι` hitting `i`. -/
theorem embWith_nonempty {m : ℕ} (hm_pos : 0 < m) (hm : m ≤ Fintype.card ι) (i : ι) :
    ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i).Nonempty := by
  rw [← Finset.card_pos]
  by_contra hle
  have h0 : ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i).card = 0 :=
    Nat.le_zero.mp (not_lt.mp hle)
  have hmul := (card_emb_partition_mul hm i).2
  rw [h0, zero_mul] at hmul
  have htot : 0 < Fintype.card (Fin m ↪ ι) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact Nat.descFactorial_pos.mpr hm
  exact (Nat.mul_pos hm_pos htot).ne' hmul.symm

/-- Splitting `uniformOfFintype (Fin m ↪ ι)` on whether `∃ t, f t = i` yields a binary mixture
with exact weight `worRate m |ι| hm = m / |ι|`. -/
theorem uniformOfFintype_emb_eq_mix {m : ℕ} (hm_pos : 0 < m) (hm_lt : m < Fintype.card ι) (i : ι) :
    have : Nonempty (Fin m ↪ ι) := nonempty_fin_embedding hm_lt.le
    uniformOfFintype (Fin m ↪ ι) =
      mix (worRate m (Fintype.card ι) hm_lt.le)
        (uniformOfFinset
          ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i)
          (embWith_nonempty hm_pos hm_lt.le i))
        (uniformOfFinset
          ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i)
          (embWithout_nonempty hm_lt i)) := by
  have : Nonempty (Fin m ↪ ι) := nonempty_fin_embedding hm_lt.le
  have hpart := uniformOfFintype_eq_mix_filter (Ω := Fin m ↪ ι) (fun f => ∃ t : Fin m, f t = i)
    (embWith_nonempty hm_pos hm_lt.le i) (embWithout_nonempty hm_lt i)
  have hrate :
      (⟨(((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i).card : ℝ) /
          Fintype.card (Fin m ↪ ι),
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
          (by exact_mod_cast Finset.card_filter_le Finset.univ _)⟩ : I) =
        worRate m (Fintype.card ι) hm_lt.le := by
    ext
    dsimp only [worRate_coe]
    have hmul :
        (((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i).card : ℝ) *
          Fintype.card ι =
        (m : ℝ) * Fintype.card (Fin m ↪ ι) := by
      exact_mod_cast (card_emb_partition_mul hm_lt.le i).2
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin m ↪ ι) := Nat.cast_pos.mpr Fintype.card_pos
    have hn_pos : (0 : ℝ) < Fintype.card ι :=
      Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le m) hm_lt)
    rw [div_eq_div_iff hcard_pos.ne' hn_pos.ne']
    exact hmul
  simpa only [hrate] using hpart

omit [Fintype ι] [DecidableEq ι] in
private theorem exists_perm_comp_emb_eq [Finite ι] {m : ℕ} (g₁ g₂ : Fin m ↪ ι) :
    ∃ π : Equiv.Perm ι, ∀ t : Fin m, π (g₁ t) = g₂ t := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let toImg (g : Fin m ↪ ι) : Fin m ≃ Finset.univ.image g := Equiv.ofBijective
    (fun t => ⟨g t, Finset.mem_image_of_mem g (Finset.mem_univ t)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => g.injective (congrArg Subtype.val h), by
        rw [Fintype.card_fin, Fintype.card_coe, Finset.card_image_of_injective _ g.injective,
          Finset.card_univ, Fintype.card_fin]⟩)
  have hcardC :
      Fintype.card {x : ι // x ∉ Finset.univ.image g₁} =
        Fintype.card {x : ι // x ∉ Finset.univ.image g₂} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe,
      Finset.card_image_of_injective _ g₁.injective, Finset.card_image_of_injective _ g₂.injective]
  let π : Equiv.Perm ι :=
    (Equiv.sumCompl (· ∈ Finset.univ.image g₁)).symm.trans
      ((Equiv.sumCongr ((toImg g₁).symm.trans (toImg g₂)) (Fintype.equivOfCardEq hcardC)).trans
        (Equiv.sumCompl (· ∈ Finset.univ.image g₂)))
  refine ⟨π, fun t => ?_⟩
  have hmem : g₁ t ∈ Finset.univ.image g₁ := Finset.mem_image_of_mem g₁ (Finset.mem_univ t)
  have hsymm : (toImg g₁).symm ⟨g₁ t, hmem⟩ = t := (toImg g₁).injective (by simp [toImg])
  simp [π, Equiv.sumCompl_symm_apply_of_pos hmem, hsymm, toImg]

/-- **WOR swap coupling**: for `0 < m < |ι|` and any coordinate `i : ι`, there is an exact
coupling `ω` between uniform `m`-injections avoiding `i` and uniform `m`-injections hitting `i`
such that every pair `(f, g)` in `ω.support` is `HammingAdjacent` (differing at a single slot). -/
theorem worSwapCoupling {m : ℕ} (hm_pos : 0 < m) (hm_lt : m < Fintype.card ι) (i : ι) :
    ∃ ω : PMF ((Fin m ↪ ι) × (Fin m ↪ ι)),
      IsCoupling ω
        (uniformOfFinset
          ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i)
          (embWithout_nonempty hm_lt i))
        (uniformOfFinset
          ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i)
          (embWith_nonempty hm_pos hm_lt.le i)) ∧
      ∀ p ∈ ω.support, HammingAdjacent (⇑p.1) (⇑p.2) := by
  set A := (Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i
  set B := (Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i
  have : Nonempty A := Finset.nonempty_coe_sort.mpr (embWithout_nonempty hm_lt i)
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let Φ : A × Fin m → Fin m ↪ ι := fun p =>
    replaceEmbAt p.1.val i (Finset.mem_filter.mp p.1.property).2 p.2
  let ω : PMF ((Fin m ↪ ι) × (Fin m ↪ ι)) :=
    (uniformOfFintype (A × Fin m)).map fun p => (p.1.val, Φ p)
  refine ⟨ω, ⟨?_, ?_⟩, fun p hp => ?_⟩
  · change ((uniformOfFintype (A × Fin m)).map fun p => (p.1.val, Φ p)).map Prod.fst = _
    rw [PMF.map_comp, show Prod.fst ∘ (fun p : A × Fin m => (p.1.val, Φ p)) =
        Subtype.val ∘ Prod.fst from rfl, ← PMF.map_comp, uniformOfFintype_prod_map_fst,
      uniformOfFintype_finset_map_val]
  · change ((uniformOfFintype (A × Fin m)).map fun p => (p.1.val, Φ p)).map Prod.snd = _
    rw [PMF.map_comp]
    refine uniformOfFintype_map_eq_uniformOfFinset_of_equiv Φ B (embWith_nonempty hm_pos hm_lt.le i)
      (fun p => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.2, by simp [Φ, replaceEmbAt_apply]⟩⟩)
      fun g₁ hg₁ g₂ hg₂ => ?_
    obtain ⟨k₁, hk₁⟩ := (Finset.mem_filter.mp hg₁).2
    obtain ⟨k₂, hk₂⟩ := (Finset.mem_filter.mp hg₂).2
    let τ : Equiv.Perm (Fin m) := Equiv.swap k₁ k₂
    obtain ⟨π, hπ⟩ := exists_perm_comp_emb_eq (τ.toEmbedding.trans g₁) g₂
    have hπi : π i = i := by
      simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, τ,
        Equiv.swap_apply_right, hk₁, hk₂] using hπ k₂
    let act (π' : Equiv.Perm ι) (hπ'i : π' i = i) (τ' : Equiv.Perm (Fin m)) :
        A × Fin m → A × Fin m := fun p =>
      (⟨τ'.toEmbedding.trans (p.1.val.trans π'.toEmbedding),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨t, ht⟩ =>
          (Finset.mem_filter.mp p.1.property).2 ⟨τ' t, π'.injective (ht.trans hπ'i.symm)⟩⟩⟩,
        τ'.symm p.2)
    let e : A × Fin m ≃ A × Fin m :=
      { toFun := act π hπi τ
        invFun := act π.symm (π.injective (by simp [hπi])) τ.symm
        left_inv := fun ⟨⟨_, _⟩, _⟩ =>
          Prod.ext (Subtype.ext (DFunLike.ext _ _ fun _ => by simp [act])) (by simp [act])
        right_inv := fun ⟨⟨_, _⟩, _⟩ =>
          Prod.ext (Subtype.ext (DFunLike.ext _ _ fun _ => by simp [act])) (by simp [act]) }
    refine ⟨e, fun p => ?_⟩
    have hΦ_eq : Φ (e p) = τ.toEmbedding.trans ((Φ p).trans π.toEmbedding) := by
      ext t
      by_cases ht : t = τ.symm p.2
      · subst ht; simp [Φ, e, act, replaceEmbAt_apply, hπi]
      · have ht' : τ t ≠ p.2 := fun h => ht (τ.injective (by simpa using h))
        simp [Φ, e, act, replaceEmbAt_apply, ht, ht']
    rw [hΦ_eq]
    refine ⟨fun h => DFunLike.ext _ _ fun t => π.injective ?_, fun h => DFunLike.ext _ _ fun t => by
        simpa only [h, Function.Embedding.trans_apply, Equiv.toEmbedding_apply] using hπ t⟩
    simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
      using (congrArg (fun g : Fin m ↪ ι => g (τ.symm t)) h).trans (hπ (τ.symm t)).symm
  · obtain ⟨q, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact replaceEmbAt_hammingAdjacent q.1.val i (Finset.mem_filter.mp q.1.property).2 q.2

end SwapCoupling

/-- **Uniform without-replacement (WOR) subsampling amplification (replacement adjacency)**:
if `M : (Fin m → X) → PMF R` is `(ε, δ)`-DP under `HammingAdjacent` with `0 ≤ ε`, then running
`M` on a uniform ordered `m`-subsample of `x : ι → X` (`m ≤ |ι|`) is
`(log (1 + (m / |ι|) * (exp ε - 1)), (m / |ι|) * δ)`-DP under `HammingAdjacent`. No symmetry or
permutation-invariance hypothesis on `M` is required. -/
theorem differentiallyPrivate_worSubsample [Fintype ι]
    (m : ℕ) (hm : m ≤ Fintype.card ι) {M : (Fin m → X) → PMF R}
    {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) :
    DifferentiallyPrivate HammingAdjacent
      (fun x : ι → X => (worSubsample m hm x).bind M)
      (amplifiedEpsilon (worRate m (Fintype.card ι) hm) ε)
      (ENNReal.ofReal (worRate m (Fintype.card ι) hm) * δ) := by
  classical
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro x y hxy
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [worSubsample_zero, hockeyStick_self le_rfl]
  rcases eq_or_lt_of_le hm with rfl | hm_lt
  · have hn_pos : 0 < Fintype.card ι := hm_pos
    rw [worRate_self hn_pos, amplifiedEpsilon_one_rate]
    simp only [Set.Icc.coe_one, ENNReal.ofReal_one, one_mul]
    have : Nonempty (Fin (Fintype.card ι) ↪ ι) := nonempty_fin_embedding le_rfl
    simp only [worSubsample, PMF.bind_map]
    refine hockeyStick_bind_mixture_le_of_le _ (uniformOfFintype (Fin (Fintype.card ι) ↪ ι))
      _ _ fun f _ => DifferentiallyPrivate.iff_hockeyStick_le.mp hM ?_
    exact fun _ ht₁ _ ht₂ => f.injective (hxy ht₁ ht₂)
  by_cases heq : x = y
  · subst heq
    rw [hockeyStick_self
      (ENNReal.one_le_ofReal.mpr (Real.one_le_exp (amplifiedEpsilon_nonneg _ hε)))]
    exact zero_le
  obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
  set γ := worRate m (Fintype.card ι) hm
  set A := (Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i
  set B := (Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i
  have hA : A.Nonempty := embWithout_nonempty hm_lt i
  have hB : B.Nonempty := embWith_nonempty hm_pos hm i
  have hsplit (z : ι → X) :
      (worSubsample m hm z).bind M =
        mix γ
          ((uniformOfFinset B hB).bind fun f => M (z ∘ f))
          ((uniformOfFinset A hA).bind fun f => M (z ∘ f)) := by
    have : Nonempty (Fin m ↪ ι) := nonempty_fin_embedding hm
    rw [worSubsample, PMF.bind_map, uniformOfFintype_emb_eq_mix hm_pos hm_lt i, mix_bind]
    rfl
  have hbase_eq :
      ((uniformOfFinset A hA).bind fun f => M (x ∘ f)) =
        ((uniformOfFinset A hA).bind fun f => M (y ∘ f)) := by
    refine Probability.PMF.bind_congr_on_support _ _ _ fun f hf => ?_
    have hfi : ¬ ∃ t : Fin m, f t = i :=
      (Finset.mem_filter.mp ((Probability.PMF.mem_support_uniformOfFinset_iff _ _).mp hf)).2
    congr 1
    funext t
    exact hxy.eq_of_ne hi fun h => hfi ⟨t, h⟩
  rw [hsplit x, hsplit y, ← hbase_eq]
  refine hockeyStick_mix_amplified_le γ hε ?_ ?_
  · refine hockeyStick_bind_mixture_le_of_le _ (uniformOfFinset B hB) _ _ fun f _ =>
      DifferentiallyPrivate.iff_hockeyStick_le.mp hM fun _ ht₁ _ ht₂ => f.injective (hxy ht₁ ht₂)
  · obtain ⟨ω, ⟨hω1, hω2⟩, hω_adj⟩ := worSwapCoupling hm_pos hm_lt i
    rw [← hω2, ← hω1, PMF.bind_map, PMF.bind_map]
    refine hockeyStick_bind_mixture_le_of_le _ ω _ _ fun p hp =>
      DifferentiallyPrivate.iff_hockeyStick_le.mp hM ?_
    have hadj := (hω_adj p hp).symm
    exact fun _ ht₁ _ ht₂ => hadj (fun h => ht₁ (congrArg x h)) (fun h => ht₂ (congrArg x h))

/-- Pure-DP specialization of `differentiallyPrivate_worSubsample`. -/
theorem differentiallyPrivate_worSubsample_of_pure [Fintype ι]
    (m : ℕ) (hm : m ≤ Fintype.card ι) {M : (Fin m → X) → PMF R}
    {ε : ℝ} (hε : 0 ≤ ε) (hM : DifferentiallyPrivate HammingAdjacent M ε 0) :
    DifferentiallyPrivate HammingAdjacent
      (fun x : ι → X => (worSubsample m hm x).bind M)
      (amplifiedEpsilon (worRate m (Fintype.card ι) hm) ε) 0 := by
  simpa only [mul_zero] using differentiallyPrivate_worSubsample m hm hε hM

private theorem worSubsample_option_without_eq [Fintype ι]
    {m : ℕ} (hm : m ≤ Fintype.card ι) (v : X) (x : ι → X) :
    have hm_lt : m < Fintype.card (Option ι) := by
      rw [Fintype.card_option]; exact Nat.lt_succ_of_le hm
    (uniformOfFinset
        ((Finset.univ : Finset (Fin m ↪ Option ι)).filter fun f => ¬ ∃ t : Fin m, f t = none)
        (by classical exact embWithout_nonempty hm_lt none)).map (fun (f : Fin m ↪ Option ι) =>
          (Option.elim · v x) ∘ ⇑f) =
      worSubsample m hm x := by
  classical
  intro hm_lt
  have : Nonempty (Fin m ↪ ι) := nonempty_fin_embedding hm
  set A := (Finset.univ : Finset (Fin m ↪ Option ι)).filter fun f => ¬ ∃ t : Fin m, f t = none
  have hA : A.Nonempty := embWithout_nonempty hm_lt none
  have : Nonempty A := Finset.nonempty_coe_sort.mpr hA
  let lift : (Fin m ↪ ι) → A := fun f =>
    ⟨f.trans Function.Embedding.some,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨_, ht⟩ => Option.some_ne_none _ ht⟩⟩
  have hbij : Function.Bijective lift := by
    refine ⟨fun _ _ h => DFunLike.ext _ _ fun t => Option.some.inj
        (congrArg (fun p : A => p.val t) h), fun ⟨g, hg⟩ => ?_⟩
    have hnone : ¬ ∃ t : Fin m, g t = none := (Finset.mem_filter.mp hg).2
    have hsome (t : Fin m) : ∃ j : ι, g t = some j := by
      cases hgt : g t with
      | none => exact absurd ⟨t, hgt⟩ hnone
      | some j => exact ⟨j, rfl⟩
    let f : Fin m ↪ ι :=
      ⟨fun t => (hsome t).choose, fun t₁ t₂ h => g.injective (by
        have h1 := (hsome t₁).choose_spec
        have h2 := (hsome t₂).choose_spec
        dsimp only at h
        rw [h1, h2, h])⟩
    exact ⟨f, Subtype.ext (DFunLike.ext _ _ fun t => (hsome t).choose_spec.symm)⟩
  rw [worSubsample, ← uniformOfFintype_finset_map_val A, PMF.map_comp]
  symm
  relabel_uniform Equiv.ofBijective lift hbij with f

private theorem worSubsample_option_eq_mix [Fintype ι]
    {m : ℕ} (hm_pos : 0 < m) (hm : m ≤ Fintype.card ι) (v : X) (x : ι → X) :
    have hm' : m ≤ Fintype.card (Option ι) := by
      rw [Fintype.card_option]; exact Nat.le_succ_of_le hm
    worSubsample m hm' (Option.elim · v x) =
      mix (worRate m (Fintype.card ι + 1) (Nat.le_succ_of_le hm))
        ((uniformOfFinset
            ((Finset.univ : Finset (Fin m ↪ Option ι)).filter fun f => ∃ t : Fin m, f t = none)
            (by classical exact embWith_nonempty hm_pos hm' none)).map fun (f : Fin m ↪ Option ι) =>
              (Option.elim · v x) ∘ ⇑f)
        (worSubsample m hm x) := by
  classical
  intro hm'
  have hm_lt : m < Fintype.card (Option ι) := by
    rw [Fintype.card_option]; exact Nat.lt_succ_of_le hm
  have hrate : worRate m (Fintype.card (Option ι)) hm' =
      worRate m (Fintype.card ι + 1) (Nat.le_succ_of_le hm) := by
    ext; simp [Fintype.card_option]
  have : Nonempty (Fin m ↪ Option ι) := nonempty_fin_embedding hm'
  rw [worSubsample, uniformOfFintype_emb_eq_mix hm_pos hm_lt none, mix_map,
    worSubsample_option_without_eq hm v x, hrate]

/-- **WOR add/remove amplification (add direction, `m` out of `n + 1` vs. `n`)**: adding a record
`v` to `x : ι → X` (forming `Option.elim · v x : Option ι → X`) changes the output law of an
`(ε, δ)`-DP mechanism under `HammingAdjacent` by hockey-stick divergence at most
`(m / (|ι| + 1)) * δ` at factor `exp (amplifiedEpsilon (m / (|ι| + 1)) ε)`. -/
theorem hockeyStick_worSubsample_option_le [Fintype ι]
    (m : ℕ) (hm : m ≤ Fintype.card ι) {M : (Fin m → X) → PMF R}
    {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (v : X) (x : ι → X) :
    have hm' : m ≤ Fintype.card (Option ι) := by
      rw [Fintype.card_option]; exact Nat.le_succ_of_le hm
    hockeyStick
        (ENNReal.ofReal (Real.exp
          (amplifiedEpsilon (worRate m (Fintype.card ι + 1) (Nat.le_succ_of_le hm)) ε)))
        ((worSubsample m hm' (Option.elim · v x)).bind M)
        ((worSubsample m hm x).bind M) ≤
      ENNReal.ofReal (worRate m (Fintype.card ι + 1) (Nat.le_succ_of_le hm)) * δ := by
  classical
  intro hm'
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [worSubsample_zero, hockeyStick_self le_rfl]
  have hm_lt : m < Fintype.card (Option ι) := by
    rw [Fintype.card_option]; exact Nat.lt_succ_of_le hm
  rw [worSubsample_option_eq_mix hm_pos hm v x, mix_bind, PMF.bind_map,
    hockeyStick_mix_right_amplified _ hε]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  obtain ⟨ω, ⟨hω1, hω2⟩, hω_adj⟩ := worSwapCoupling (ι := Option ι) hm_pos hm_lt none
  rw [← worSubsample_option_without_eq hm v x, PMF.bind_map, ← hω2, ← hω1, PMF.bind_map,
    PMF.bind_map]
  refine hockeyStick_bind_mixture_le_of_le _ ω _ _ fun p hp =>
    DifferentiallyPrivate.iff_hockeyStick_le.mp hM ?_
  have hadj := (hω_adj p hp).symm
  exact fun _ ht₁ _ ht₂ => hadj
    (fun h => ht₁ (congrArg (Option.elim · v x) h))
    (fun h => ht₂ (congrArg (Option.elim · v x) h))

/-- **WOR add/remove amplification (remove direction, `m` out of `n` vs. `n + 1`)**: removing a
record `v` from `Option.elim · v x : Option ι → X` changes the output law of an `(ε, δ)`-DP
mechanism under `HammingAdjacent` by hockey-stick divergence at most `(m / (|ι| + 1)) * δ` at
factor `exp (amplifiedEpsilon (m / (|ι| + 1)) ε)`. -/
theorem hockeyStick_option_worSubsample_le [Fintype ι]
    (m : ℕ) (hm : m ≤ Fintype.card ι) {M : (Fin m → X) → PMF R}
    {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (v : X) (x : ι → X) :
    have hm' : m ≤ Fintype.card (Option ι) := by
      rw [Fintype.card_option]; exact Nat.le_succ_of_le hm
    hockeyStick
        (ENNReal.ofReal (Real.exp
          (amplifiedEpsilon (worRate m (Fintype.card ι + 1) (Nat.le_succ_of_le hm)) ε)))
        ((worSubsample m hm x).bind M)
        ((worSubsample m hm' (Option.elim · v x)).bind M) ≤
      ENNReal.ofReal (worRate m (Fintype.card ι + 1) (Nat.le_succ_of_le hm)) * δ := by
  classical
  intro hm'
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [worSubsample_zero, hockeyStick_self le_rfl]
  have hm_lt : m < Fintype.card (Option ι) := by
    rw [Fintype.card_option]; exact Nat.lt_succ_of_le hm
  rw [worSubsample_option_eq_mix hm_pos hm v x, mix_bind, PMF.bind_map]
  refine (hockeyStick_right_mix_amplified_le _ hε _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  obtain ⟨ω, ⟨hω1, hω2⟩, hω_adj⟩ := worSwapCoupling (ι := Option ι) hm_pos hm_lt none
  rw [← worSubsample_option_without_eq hm v x, PMF.bind_map, ← hω1, ← hω2, PMF.bind_map,
    PMF.bind_map]
  refine hockeyStick_bind_mixture_le_of_le _ ω _ _ fun p hp =>
    DifferentiallyPrivate.iff_hockeyStick_le.mp hM ?_
  have hadj := hω_adj p hp
  exact fun _ ht₁ _ ht₂ => hadj
    (fun h => ht₁ (congrArg (Option.elim · v x) h))
    (fun h => ht₂ (congrArg (Option.elim · v x) h))

open Classical in
/-- Uniform distribution on unordered `m`-element subsets of `ι` (for `m ≤ |ι|`). -/
@[expose] noncomputable def worSubsampleSubset [Fintype ι] (m : ℕ) (hm : m ≤ Fintype.card ι) :
    PMF {s : Finset ι // s.card = m} :=
  letI : Nonempty {s : Finset ι // s.card = m} :=
    let ⟨s, hs⟩ := Finset.powersetCard_nonempty (s := (Finset.univ : Finset ι)) (n := m).mpr
      (by simpa only [Finset.card_univ] using hm)
    ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩⟩
  uniformOfFintype {s : Finset ι // s.card = m}

/-- Forgetting the ordering of a uniform injection `Fin m ↪ ι` yields the uniform distribution on
unordered `m`-element subsets `worSubsampleSubset m hm`. -/
theorem map_image_uniformOfFintype_emb [Fintype ι] [DecidableEq ι]
    (m : ℕ) (hm : m ≤ Fintype.card ι) :
    have : Nonempty (Fin m ↪ ι) := nonempty_fin_embedding hm
    (uniformOfFintype (Fin m ↪ ι)).map
        (fun (f : Fin m ↪ ι) => (⟨Finset.univ.image f, by
          rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]⟩ :
            {s : Finset ι // s.card = m})) =
      worSubsampleSubset m hm := by
  have : Nonempty (Fin m ↪ ι) := nonempty_fin_embedding hm
  have hne : (Finset.univ.powersetCard m : Finset (Finset ι)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa only [Finset.card_univ] using hm)
  obtain ⟨s₀, hs₀⟩ := hne
  have : Nonempty {s : Finset ι // s.card = m} := ⟨⟨s₀, (Finset.mem_powersetCard.mp hs₀).2⟩⟩
  rw [worSubsampleSubset]
  refine eq_uniformOfFintype_of_forall_eq fun s₁ s₂ => ?_
  have hfib (s : {s : Finset ι // s.card = m}) :
      ((uniformOfFintype (Fin m ↪ ι)).map fun (f : Fin m ↪ ι) =>
          (⟨Finset.univ.image f, by
            rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ,
              Fintype.card_fin]⟩ : {s : Finset ι // s.card = m})) s =
        (Nat.factorial m : ℝ≥0∞) * (Fintype.card (Fin m ↪ ι) : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype]
    simp only [uniformOfFintype_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have heqv : {f : Fin m ↪ ι // Finset.univ.image f = s.val} ≃ (Fin m ≃ s.val) :=
      { toFun := fun ⟨f, hf⟩ =>
          Equiv.ofBijective
            (fun t => ⟨f t, hf ▸ Finset.mem_image_of_mem f (Finset.mem_univ t)⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun _ _ h => f.injective (congrArg Subtype.val h), by
                rw [Fintype.card_fin, Fintype.card_coe, s.property]⟩)
        invFun := fun e =>
          ⟨e.toEmbedding.trans (Function.Embedding.subtype _), by
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
              Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
            exact ⟨fun ⟨t, ht⟩ => ht ▸ (e t).property, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩⟩
        left_inv := fun ⟨_, _⟩ => by ext t; rfl
        right_inv := fun _ => by ext t; rfl }
    have hcard :
        (Finset.univ.filter fun f : Fin m ↪ ι => s = ⟨Finset.univ.image f, by
          rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ,
            Fintype.card_fin]⟩).card = Nat.factorial m := by
      have hfilt :
          (Finset.univ.filter fun f : Fin m ↪ ι => s = ⟨Finset.univ.image f, by
            rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ,
              Fintype.card_fin]⟩) =
          Finset.univ.filter fun f : Fin m ↪ ι => Finset.univ.image f = s.val := by
        ext f; simp [Subtype.ext_iff, eq_comm]
      have hperm : (Fin m ≃ s.val) ≃ Equiv.Perm (Fin m) :=
        Equiv.equivCongr (Equiv.refl (Fin m))
          (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, s.property])).symm
      rw [hfilt, ← Fintype.card_subtype, Fintype.card_congr heqv, Fintype.card_congr hperm,
        Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hcard
  rw [hfib s₁, hfib s₂]

/-- **Unordered `m`-subset WOR amplification for histogram mechanisms**: if
`M : Histogram X → PMF R` is `(ε, δ)`-DP under fixed-weight-`m` replacement adjacency
(`histogramL1Dist h₁ h₂ ≤ 2` on weight-`m` histograms), then sampling a uniform unordered
`m`-subset via `worSubsampleSubset` and running `M` on the subset's histogram is
`(amplifiedEpsilon (m / |ι|) ε, (m / |ι|) * δ)`-DP under `HammingAdjacent`. -/
theorem differentiallyPrivate_worSubsampleSubset_histogram [Fintype ι] [Fintype X] [DecidableEq X]
    (m : ℕ) (hm : m ≤ Fintype.card ι) {M : Histogram X → PMF R}
    {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate
      (fun h₁ h₂ => histogramWeight h₁ = m ∧ histogramWeight h₂ = m ∧ histogramL1Dist h₁ h₂ ≤ 2)
      M ε δ) :
    DifferentiallyPrivate HammingAdjacent
      (fun x : ι → X =>
        (worSubsampleSubset m hm).bind fun s => M (rowCount fun j : s.val => x j))
      (amplifiedEpsilon (worRate m (Fintype.card ι) hm) ε)
      (ENNReal.ofReal (worRate m (Fintype.card ι) hm) * δ) := by
  classical
  have hbase : DifferentiallyPrivate HammingAdjacent (fun v : Fin m → X => M (rowCount v)) ε δ := by
    refine hM.comp (rowCount (ι := Fin m) (X := X)) fun v₁ v₂ hv => ?_
    refine ⟨by rw [histogramWeight_rowCount, Fintype.card_fin],
      by rw [histogramWeight_rowCount, Fintype.card_fin], ?_⟩
    exact (histogramL1Dist_rowCount_le_two_mul_hammingDist v₁ v₂).trans
      (Nat.mul_le_mul_left 2 (hammingAdjacent_iff_hammingDist_le_one.mp hv))
  have hwor := differentiallyPrivate_worSubsample m hm hε hbase
  have hlaw (x : ι → X) :
      (worSubsampleSubset m hm).bind (fun s => M (rowCount fun j : s.val => x j)) =
        (worSubsample m hm x).bind (fun v => M (rowCount v)) := by
    have : Nonempty (Fin m ↪ ι) := nonempty_fin_embedding hm
    rw [← map_image_uniformOfFintype_emb m hm, worSubsample, PMF.bind_map, PMF.bind_map]
    congr 1 with f : 1
    dsimp only [Function.comp_def]
    congr 1
    funext a
    simp only [rowCount_apply]
    let pre (j : ↥(Finset.univ.image f)) : Fin m :=
      Classical.choose (Finset.mem_image.mp j.property)
    have hpre (j : ↥(Finset.univ.image f)) : f (pre j) = j.val :=
      (Classical.choose_spec (Finset.mem_image.mp j.property)).2
    refine Finset.card_bij (fun j _ => pre j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (congrArg x (hpre j)).trans hj
    · intro j₁ _ j₂ _ h
      exact Subtype.ext ((hpre j₁).symm.trans ((congrArg f h).trans (hpre j₂)))
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      let j : ↥(Finset.univ.image f) := ⟨f t, Finset.mem_image_of_mem f (Finset.mem_univ t)⟩
      refine ⟨j, by simpa [j] using ht, f.injective (hpre j)⟩
  simpa only [hlaw] using hwor

end WORSubsampling

end Cslib.Privacy
