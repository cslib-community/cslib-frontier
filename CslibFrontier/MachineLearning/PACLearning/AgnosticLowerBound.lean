/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.MachineLearning.PACLearning.Defs
public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.MachineLearning.PACLearning.AgnosticVCSharp
public import CslibFrontier.MachineLearning.PACLearning.EpsilonNet
public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import CslibFrontier.MachineLearning.PACLearning.VCDimension
import CslibFrontier.Foundations.MeasureTheory.MeasurableSpace.Embedding
import CslibFrontier.MachineLearning.PACLearning.OneInclusionGraph
import CslibFrontier.MachineLearning.PACLearning.VCLowerBound
import CslibFrontier.MachineLearning.PACLearning.VCUpperBound
import CslibFrontier.Probability.ChiSquare
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.Hellinger
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.Minimax.Assouad
import CslibFrontier.Probability.Minimax.LeCam
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product

/-!
# Quantitative PAC and Agnostic Sample-Complexity Lower Bounds

This module completes the quantitative two-sided Fundamental Theorem of Statistical Learning
([ShalevShwartzBenDavid2014, Theorem 6.8, Section 6.4, pp. 72–73]):

* **Realizable `Ω(log (1 / δ) / ε)` lower bound** (`realizable_log_lower_bound_of_agree_disagree`,
  `realizable_log_lower_bound_of_isRPACLearnerFor`): for any class with two concepts that agree on
  one point and disagree on another (in particular whenever `2 ≤ evcDim C`), every randomized
  `(ε, δ)`-PAC learner over the realizable distributions with `ε ≤ 1 / 4` uses
  `m ≥ log (1 / (2 δ)) / (4 ε)` examples. Combined with the EHKV lower bound from `VCLowerBound`,
  `realizable_lower_bound_of_isRPACLearnerFor` gives `Ω((d + log (1 / δ)) / ε)` for `ε ≤ 1 / 8`,
  `δ < 1 / 14`.
* **Agnostic `Ω(log (1 / δ) / ε²)` lower bound** (`agnostic_log_lower_bound_of_isRPACLearnerFor`):
  whenever `1 ≤ evcDim C`, a two-point `1/2 ± 2ε` coin distinguishing argument using Le Cam's
  method and the discrete Bretagnolle–Huber inequality gives `m ≥ log (1 / (4 δ)) / (88 ε²)` for
  every randomized agnostic `(ε, δ)`-PAC learner with `ε ≤ 1 / 8`.
* **Uniform-convergence `Ω((d + log (1 / δ)) / ε²)` lower bound**
  (`uniformConvergence_lower_bound`): every uniform-convergence sample size `m` with `ε ≤ 1 / 16`
  and `δ < 1 / 6` implies agnostic `(2ε, δ)`-PAC learnability via ERM (`exists_isERM`,
  `IsRepresentative.error_le_optimalError_add`), forcing
  `m ≥ (d + 8 log (1 / (4 δ))) / (5632 ε²)`.
* **Agnostic `Ω(d / ε²)` lower bound** (`agnostic_shattered_lower_bound_of_isRPACLearnerFor`,
  `agnostic_vcDim_lower_bound_of_isRPACLearnerFor`): following the `2 ^ |W|` hypercube of
  `1/2 ± 2ε` distributions from [ShalevShwartzBenDavid2014, Section 28.2], exact
  characterization of `optimalError` and excess risk combines with `assouad_avg_ge`, Pinsker's
  inequality, and `χ²` KL bounds (replacing Lemma 28.1 / Slud's inequality) to give
  `m ≥ d / (704 ε²)` for all `ε ≤ 1 / 8` and `δ < 1 / 6`.
* **Combined lower bounds and two-sided Fundamental Theorem**
  (`agnostic_lower_bound_of_isRPACLearnerFor`,
  `fundamental_theorem_quantitative_uniformConvergence`,
  `fundamental_theorem_quantitative_agnostic`, `fundamental_theorem_quantitative_realizable`,
  `fundamental_theorem_quantitative`): proves matching two-sided bounds across all three items of
  PAC, and realizable PAC) on countable domains with measurable singletons, pairing the lower
  bounds here with the upper bounds from `VCUpperBound`, `OneInclusionGraph`, and
  `AgnosticVCSharp`.

## Main results

* `Cslib.MachineLearning.PACLearning.realizable_log_lower_bound_of_agree_disagree`
* `Cslib.MachineLearning.PACLearning.realizable_log_lower_bound_of_isRPACLearnerFor`
* `Cslib.MachineLearning.PACLearning.realizable_lower_bound_of_isRPACLearnerFor`
* `Cslib.MachineLearning.PACLearning.agnostic_log_lower_bound_of_isRPACLearnerFor`
* `Cslib.MachineLearning.PACLearning.agnostic_shattered_lower_bound_of_isRPACLearnerFor`
* `Cslib.MachineLearning.PACLearning.agnostic_vcDim_lower_bound_of_isRPACLearnerFor`
* `Cslib.MachineLearning.PACLearning.agnostic_lower_bound_of_isRPACLearnerFor`
* `Cslib.MachineLearning.PACLearning.uniformConvergence_lower_bound`
* `Cslib.MachineLearning.PACLearning.fundamental_theorem_quantitative_uniformConvergence`
* `Cslib.MachineLearning.PACLearning.fundamental_theorem_quantitative_agnostic`
* `Cslib.MachineLearning.PACLearning.fundamental_theorem_quantitative_realizable`
* `Cslib.MachineLearning.PACLearning.fundamental_theorem_quantitative`

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

open MeasureTheory InformationTheory Set Finset
open scoped ENNReal NNReal unitInterval

namespace Cslib.MachineLearning.PACLearning

/-! ### Probability helpers: Bretagnolle–Huber and quarter-perturbed coins -/

section ProbHelpers

open Cslib.Probability Cslib.Probability.PMF

private theorem one_sub_dist_ge_half_exp_neg_klDiv {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {p q : PMF α}
    (hsupp : p.support ⊆ q.support) :
    (1 / 2 : ℝ) * Real.exp (-(klDiv p.toMeasure q.toMeasure).toReal) ≤ 1 - dist p q := by
  have hbc : Real.exp (-(klDiv p.toMeasure q.toMeasure).toReal / 2) ≤ bhattacharyya p q := by
    rw [toReal_klDiv_toMeasure hsupp]
    exact exp_neg_half_sum_mul_log_div_le_bhattacharyya hsupp
  have hexp_sq :
      Real.exp (-(klDiv p.toMeasure q.toMeasure).toReal) ≤ bhattacharyya p q ^ 2 := by
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hbc 2
    rwa [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) *
      (-(klDiv p.toMeasure q.toMeasure).toReal / 2) =
      -(klDiv p.toMeasure q.toMeasure).toReal by push_cast; ring] at hpow
  have hdist_sq : dist p q ^ 2 ≤ 1 - bhattacharyya p q ^ 2 := by
    refine (dist_sq_le_hellingerSq_mul_two_sub p q).trans_eq ?_
    rw [hellingerSq_eq_one_sub_bhattacharyya]
    ring
  have hdist_le_one : dist p q ≤ 1 := by
    have hsq1 : dist p q ^ 2 ≤ 1 := hdist_sq.trans (sub_le_self 1 (sq_nonneg _))
    nlinarith [dist_nonneg (x := p) (y := q)]
  have hprod : bhattacharyya p q ^ 2 ≤ (1 - dist p q) * (1 + dist p q) := by
    linarith
  have hfac : (1 - dist p q) * (1 + dist p q) ≤ (1 - dist p q) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hdist_le_one)
  linarith

private theorem toReal_klDiv_coin_perturbed_le_quarter {δ : ℝ} (hδ : |δ| ≤ 1 / 4)
    (p₀ p₁ : I) (hp₀ : (p₀ : ℝ) = 1 / 2 - δ) (hp₁ : (p₁ : ℝ) = 1 / 2 + δ) :
    (klDiv (coin p₀).toMeasure (coin p₁).toMeasure).toReal ≤ 22 * δ ^ 2 := by
  have habs := abs_le.mp hδ
  have hsupp : (coin p₀).support ⊆ (coin p₁).support := fun b _ =>
    Cslib.Probability.PMF.mem_support_coin_of_Ioo
      (by rw [hp₁]; linarith) (by rw [hp₁]; linarith) b
  refine (toReal_klDiv_le_chiSquare hsupp).trans ?_
  rw [chiSquare_eq_sum hsupp, Fintype.sum_bool]
  simp only [coin_apply_toReal, ↓reduceIte, Bool.false_eq_true]
  have h1sub : (1 : ℝ) - (1 / 2 + δ) = 1 / 2 - δ := by ring
  rw [hp₀, hp₁, h1sub, div_add_div _ _ (by linarith) (by linarith),
    div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  have hsq : δ ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]
    calc |δ| ^ 2 ≤ (1 / 4) ^ 2 := by gcongr
      _ = 1 / 16 := by norm_num
  have hprod : 3 / 16 ≤ (1 / 2 + δ) * (1 / 2 - δ) := by nlinarith
  calc _ = 4 * δ ^ 2 := by ring
    _ ≤ 22 * δ ^ 2 * (3 / 16) := by nlinarith [sq_nonneg δ]
    _ ≤ 22 * δ ^ 2 * ((1 / 2 + δ) * (1 / 2 - δ)) := by gcongr

private theorem exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have hpos : 0 < 1 - t := by linarith
  have hinv : (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
    have hquot : t / (1 - t) ≤ 2 * t := by
      rw [div_le_iff₀ hpos]
      nlinarith
    have hsplit : (1 - t)⁻¹ = 1 + t / (1 - t) := by
      field_simp
      ring
    rw [hsplit]
    exact (add_le_add_right hquot 1).trans (by linarith [Real.add_one_le_exp (2 * t)])
  calc Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by
        rw [neg_mul, Real.exp_neg]
    _ ≤ ((1 - t)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hpos) hinv
    _ = 1 - t := inv_inv _

end ProbHelpers

/-! ### Randomized integration and shattered concept extraction -/

section IntegrationHelpers

private theorem le_card_mul_delta_of_isRPACLearnerFor.{u} {ι α : Type*} [Fintype ι]
    [MeasurableSpace α] {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    {C : ConceptClass α Bool} {𝒟 : Set (Measure (α × Bool))}
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C 𝒟)
    (D : ι → Measure (α × Bool)) [∀ i, IsProbabilityMeasure (D i)] (hD : ∀ i, D i ∈ 𝒟)
    {lb : ℝ} (hdet : ∀ A : Learner α Bool m,
      lb ≤ ∑ i : ι, ((Measure.pi fun _ : Fin m => D i)
        {S | optimalError (D i) C + ε.val < error (D i) (A S)}).toReal) :
    lb ≤ (Fintype.card ι : ℝ) * (δ.val : ℝ) := by
  by_cases hlb0 : lb ≤ 0
  · exact hlb0.trans (by positivity)
  obtain ⟨Ω, _, Q, _, A, hA⟩ := hlearn
  let g : ι → Ω → ℝ≥0∞ := fun i ω =>
    (Measure.pi fun _ : Fin m => D i) {S | optimalError (D i) C + ε.val < error (D i) (A ω S)}
  have hg_lt_top (i : ι) (ω : Ω) : g i ω < ⊤ :=
    (measure_mono (Set.subset_univ _)).trans_lt (by rw [measure_univ]; exact ENNReal.one_lt_top)
  have hint : ∫⁻ _ : Ω, ENNReal.ofReal lb ∂Q ≤ ∑ i : ι, ∫⁻ ω : Ω, g i ω ∂Q := by
    calc ∫⁻ _ : Ω, ENNReal.ofReal lb ∂Q
        ≤ ∫⁻ ω : Ω, ∑ i : ι, g i ω ∂Q := lintegral_mono fun ω => by
          have hsum_eq :
              ENNReal.ofReal (∑ i : ι, (g i ω).toReal) = ∑ i : ι, g i ω := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
            exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hg_lt_top i ω).ne
          exact (ENNReal.ofReal_le_ofReal (hdet (A ω))).trans_eq hsum_eq
      _ = ∑ i : ι, ∫⁻ ω : Ω, g i ω ∂Q :=
          lintegral_finsetSum' Finset.univ fun i _ => (hA (D i) (hD i)).1
  have hlhs : ∫⁻ _ : Ω, ENNReal.ofReal lb ∂Q = ENNReal.ofReal lb := by
    rw [lintegral_const, measure_univ, mul_one]
  have hrhs :
      ∑ i : ι, ∫⁻ ω : Ω, g i ω ∂Q ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * δ.val) := by
    calc ∑ i : ι, ∫⁻ ω : Ω, g i ω ∂Q
        ≤ ∑ _i : ι, (δ.val : ℝ≥0∞) := Finset.sum_le_sum fun i _ => (hA (D i) (hD i)).2
      _ = (Fintype.card ι : ℝ≥0∞) * δ.val := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * δ.val) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlhs ▸ hint.trans hrhs)

private theorem exists_eq_of_setShatters {α : Type*} {C : ConceptClass α Bool} {s : Set α}
    (hs : SetShatters C s) (v : α → Bool) :
    ∃ c ∈ C, ∀ x ∈ s, c x = v x := by
  obtain ⟨c, hc, hc_eq⟩ := hs {x ∈ s | v x = true} (fun _ hx => hx.1)
  refine ⟨c, hc, fun x hx => ?_⟩
  have hmem := congrArg (x ∈ ·) hc_eq
  cases hc_x : c x <;> cases hv_x : v x <;> simp [hc_x, hv_x, hx] at hmem ⊢

private theorem exists_shattered_finset_of_le_evcDim {α : Type*} {C : ConceptClass α Bool}
    {k : ℕ} (hk0 : 0 < k) (hk : k ≤ evcDim C) :
    ∃ W : Finset α, SetShatters C ↑W ∧ k ≤ W.card := by
  by_contra hno
  push Not at hno
  rcases k with _ | k'
  · omega
  · have hk' : evcDim C ≤ k' := evcDim_le_iff.mpr fun W hW =>
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp (hno W hW))
    have hlt : evcDim C < ((k' + 1 : ℕ) : ℕ∞) :=
      hk'.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self k'))
    exact not_lt_of_ge hk hlt

private theorem exists_agree_disagree_of_two_le_evcDim {α : Type*} {C : ConceptClass α Bool}
    (hvc : 2 ≤ evcDim C) :
    ∃ c₀ ∈ C, ∃ c₁ ∈ C, ∃ x₀ x₁ : α, c₀ x₀ = c₁ x₀ ∧ c₀ x₁ ≠ c₁ x₁ := by
  classical
  obtain ⟨W, hW, hW2⟩ := exists_shattered_finset_of_le_evcDim (by decide) hvc
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := Finset.one_lt_card.mp hW2
  obtain ⟨c₀, hc₀, hc₀_eq⟩ := exists_eq_of_setShatters hW (fun _ => true)
  obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_eq_of_setShatters hW (fun x => decide (x = x₀))
  refine ⟨c₀, hc₀, c₁, hc₁, x₀, x₁, ?_, ?_⟩
  · rw [hc₀_eq x₀ hx₀, hc₁_eq x₀ hx₀]
    simp
  · rw [hc₀_eq x₁ hx₁, hc₁_eq x₁ hx₁]
    simp [hne.symm]

private theorem exists_disagree_of_one_le_evcDim {α : Type*} {C : ConceptClass α Bool}
    (hvc : 1 ≤ evcDim C) : ∃ c₀ ∈ C, ∃ c₁ ∈ C, ∃ x₀ : α, c₀ x₀ ≠ c₁ x₀ := by
  obtain ⟨W, hW, hW1⟩ := exists_shattered_finset_of_le_evcDim (by decide) hvc
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hW1
  obtain ⟨c₀, hc₀, hc₀_eq⟩ := exists_eq_of_setShatters hW (fun _ => true)
  obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_eq_of_setShatters hW (fun _ => false)
  exact ⟨c₀, hc₀, c₁, hc₁, x₀, by rw [hc₀_eq x₀ hx₀, hc₁_eq x₀ hx₀]; decide⟩

private theorem exists_shattered_card_eq_vcDim {α : Type*} {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) (hvc : 1 ≤ vcDim C) :
    ∃ W : Finset α, W.card = vcDim C ∧ SetShatters C ↑W := by
  have hne : {n : ℕ | ∃ W : Finset α, W.card = n ∧ SetShatters C ↑W}.Nonempty :=
    Set.ne_empty_iff_nonempty.mp fun h => by
      have : vcDim C = 0 := by rw [vcDim, h]; simp
      omega
  exact Nat.sSup_mem hne hbdd

end IntegrationHelpers

/-! ### Realizable quantitative lower bounds -/

section RealizableLower

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

open Cslib.Probability.PMF

private noncomputable def realizableTwoPoint {s : Type*} (x₀' x₁' : s) (y₀ y₁₀ y₁₁ : Bool)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (b : Bool) : PMF (s × Bool) :=
  (Cslib.Probability.PMF.coin ⟨1 - 2 * ε, by linarith, by linarith⟩).map fun t =>
    cond t (x₀', y₀) (x₁', cond b y₁₁ y₁₀)

private theorem isRealizableBy_realizableTwoPoint {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {C : ConceptClass α Bool} {c₀ c₁ : α → Bool}
    (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C) {x₀ x₁ : α} (hagree : c₀ x₀ = c₁ x₀)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (b : Bool) :
    let s : Set α := {x₀, x₁}
    let x₀' : s := ⟨x₀, Set.mem_insert x₀ _⟩
    let x₁' : s := ⟨x₁, Set.mem_insert_of_mem x₀ rfl⟩
    (realizableTwoPoint x₀' x₁' (c₀ x₀) (c₀ x₁) (c₁ x₁) ε hε0 hε4 b).toMeasure ∈
      realizableDistributions (restrictDomain C s) := by
  intro s x₀' x₁'
  let c : α → Bool := if b then c₁ else c₀
  refine ⟨fun x => c x, mem_restrictDomain.mpr ⟨c, by cases b <;> assumption, rfl⟩, ?_⟩
  rw [error, PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_apply]
  refine tsum_eq_zero_iff.mpr fun ⟨⟨x, hx⟩, y⟩ => ?_
  by_cases hmem : c x ≠ y
  · rw [Set.indicator_of_mem hmem]
    dsimp only [realizableTwoPoint]
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun t => ?_
    cases t <;> cases b <;> split_ifs with hxy <;> try rfl
    all_goals
      have hx' := congrArg Subtype.val (Prod.mk.inj hxy).1
      dsimp only at hx'
      rw [hx', (Prod.mk.inj hxy).2] at hmem
      simp [c, x₀', x₁', hagree] at hmem
  · exact Set.indicator_of_notMem hmem _

private theorem realizable_log_det_ge {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {C : ConceptClass α Bool} {c₀ c₁ : α → Bool}
    (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C) {x₀ x₁ : α} (hagree : c₀ x₀ = c₁ x₀) (hdiff : c₀ x₁ ≠ c₁ x₁)
    {m : ℕ} {ε : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) :
    let s : Set α := {x₀, x₁}
    let x₀' : s := ⟨x₀, Set.mem_insert x₀ _⟩
    let x₁' : s := ⟨x₁, Set.mem_insert_of_mem x₀ rfl⟩
    let D := realizableTwoPoint x₀' x₁' (c₀ x₀) (c₀ x₁) (c₁ x₁) (ε : ℝ)
      (NNReal.coe_nonneg _) hε
    ∀ A : Learner s Bool m,
      (1 - 2 * (ε : ℝ)) ^ m ≤ ∑ b : Bool, ((Measure.pi fun _ : Fin m => (D b).toMeasure)
        {S | optimalError (D b).toMeasure (restrictDomain C s) + ε.val <
          error (D b).toMeasure (A S)}).toReal := by
  intro s x₀' x₁' D A
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  have hmass0 (b : Bool) : ENNReal.ofReal (1 - 2 * (ε : ℝ)) ≤ (D b).toMeasure {(x₀', c₀ x₀)} := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    dsimp only [D, realizableTwoPoint]
    rw [PMF.map_apply]
    refine le_trans ?_ (le_tsum _ true)
    simp [coin_apply]
  have hmass1 (b : Bool) :
      ENNReal.ofReal (2 * (ε : ℝ)) ≤ (D b).toMeasure {(x₁', cond b (c₁ x₁) (c₀ x₁))} := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    dsimp only [D, realizableTwoPoint]
    rw [PMF.map_apply]
    refine le_trans ?_ (le_tsum _ false)
    simp only [Bool.cond_false, coin_apply]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let S₀ : LabeledSample s Bool m := fun _ => (x₀', c₀ x₀)
  have hsingle (b : Bool) (hmiss : A S₀ x₁' ≠ cond b (c₁ x₁) (c₀ x₁)) :
      ENNReal.ofReal (ε : ℝ) < error (D b).toMeasure (A S₀) := by
    have hlt : ENNReal.ofReal (ε : ℝ) < ENNReal.ofReal (2 * (ε : ℝ)) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    refine hlt.trans_le ((hmass1 b).trans (measure_mono ?_))
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact hmiss
  have hpi_ge (b : Bool) (hb : ENNReal.ofReal (ε : ℝ) < error (D b).toMeasure (A S₀)) :
      (1 - 2 * (ε : ℝ)) ^ m ≤ ((Measure.pi fun _ : Fin m => (D b).toMeasure)
        {S | optimalError (D b).toMeasure (restrictDomain C s) + ε.val <
          error (D b).toMeasure (A S)}).toReal := by
    have hopt : optimalError (D b).toMeasure (restrictDomain C s) = 0 :=
      IsRealizableBy.optimalError_eq_zero
        (isRealizableBy_realizableTwoPoint hc₀ hc₁ hagree (NNReal.coe_nonneg _) hε b)
    have hmem : S₀ ∈ {S | optimalError (D b).toMeasure (restrictDomain C s) + ε.val <
        error (D b).toMeasure (A S)} := by
      simpa only [Set.mem_ofPred_eq, hopt, zero_add, ENNReal.ofReal_coe_nnreal] using hb
    have hmeas_le : (ENNReal.ofReal (1 - 2 * (ε : ℝ))) ^ m ≤
        (Measure.pi fun _ : Fin m => (D b).toMeasure)
          {S | optimalError (D b).toMeasure (restrictDomain C s) + ε.val <
            error (D b).toMeasure (A S)} := by
      refine (le_trans ?_ (measure_mono (Set.singleton_subset_iff.mpr hmem)))
      rw [Measure.pi_singleton]
      dsimp only [S₀]
      rw [Finset.prod_const, Finset.card_fin]
      exact pow_le_pow_left' (hmass0 b) m
    rw [← ENNReal.ofReal_pow (by linarith)] at hmeas_le
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (hmeas_le.trans_eq (ENNReal.ofReal_toReal
        ((measure_mono (Set.subset_univ _)).trans_lt
          (by rw [measure_univ]; exact ENNReal.one_lt_top)).ne).symm)
  rw [Fintype.sum_bool]
  by_cases h0 : A S₀ x₁' = c₀ x₁
  · exact le_add_of_le_of_nonneg (hpi_ge true (hsingle true (by simpa [h0] using hdiff)))
      ENNReal.toReal_nonneg
  · exact le_add_of_nonneg_of_le ENNReal.toReal_nonneg
      (hpi_ge false (hsingle false (by simpa using h0)))

/-- **Realizable `Ω(log (1 / δ) / ε)` lower bound from two concepts with agree/disagree points**:
if `c₀, c₁ ∈ C` agree at `x₀` and disagree at `x₁`, then every randomized `(ε, δ)`-PAC learner
for `C` with `ε ≤ 1 / 4` over a family containing the realizable distributions requires at least
`log (1 / (2 δ)) / (4 ε)` samples. Note that `1 ≤ vcDim C` alone does not suffice (a 1-point
class `{const false, const true}` has `vcDim = 1` yet is exactly realizable-learnable in `1`
example for all `δ > 0`). -/
theorem realizable_log_lower_bound_of_agree_disagree.{u} {C : ConceptClass α Bool}
    {c₀ c₁ : α → Bool} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C) {x₀ x₁ : α}
    (hagree : c₀ x₀ = c₁ x₀) (hdiff : c₀ x₁ ≠ c₁ x₁)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C 𝒟) :
    Real.log (1 / (2 * (δ : ℝ))) / (4 * (ε : ℝ)) ≤ m := by
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  have hδ0 : (0 : ℝ) < δ := NNReal.coe_pos.2 δ.property.1
  let s : Set α := {x₀, x₁}
  have hs_fin : s.Finite := (Set.finite_singleton x₁).insert x₀
  have : Finite s := hs_fin.to_subtype
  have : Countable s := inferInstance
  let x₀' : s := ⟨x₀, Set.mem_insert x₀ _⟩
  let x₁' : s := ⟨x₁, Set.mem_insert_of_mem x₀ rfl⟩
  let D := realizableTwoPoint x₀' x₁' (c₀ x₀) (c₀ x₁) (c₁ x₁) (ε : ℝ) (NNReal.coe_nonneg _) hε
  have hlearn' : IsRPACLearnerFor.{_, _, u} m ε δ (restrictDomain C s)
      (realizableDistributions (restrictDomain C s)) :=
    hlearn.restrictDomain fun _ hD => h𝒟 (isRealizableBy_map_inclusion hD)
  have hprob := le_card_mul_delta_of_isRPACLearnerFor hlearn' (fun b => (D b).toMeasure)
    (isRealizableBy_realizableTwoPoint hc₀ hc₁ hagree (NNReal.coe_nonneg _) hε)
    (realizable_log_det_ge hc₀ hc₁ hagree hdiff hε)
  rw [Fintype.card_bool] at hprob
  norm_num at hprob
  have hexp_pow : Real.exp (-(4 * (ε : ℝ) * m)) ≤ (1 - 2 * (ε : ℝ)) ^ m := by
    have hstep := exp_neg_two_mul_le_one_sub (t := 2 * (ε : ℝ)) (by linarith) (by linarith)
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hstep m
    rwa [← Real.exp_natCast_mul,
      show ((m : ℝ) * (-2 * (2 * (ε : ℝ)))) = -(4 * (ε : ℝ) * m) by ring] at hpow
  have hexp_le : Real.exp (-(4 * (ε : ℝ) * m)) ≤ 2 * (δ : ℝ) := hexp_pow.trans hprob
  have hlog : Real.log (1 / (2 * (δ : ℝ))) ≤ 4 * (ε : ℝ) * m := by
    have h1 := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- **Realizable `Ω(log (1 / δ) / ε)` lower bound under `2 ≤ evcDim C`**: any binary class of VC
dimension at least `2` admits two concepts that agree on one point and disagree on another, so
every randomized `(ε, δ)`-PAC learner with `ε ≤ 1 / 4` needs at least `log (1 / (2 δ)) / (4 ε)`
examples. -/
theorem realizable_log_lower_bound_of_isRPACLearnerFor.{u} {C : ConceptClass α Bool}
    (hvc : 2 ≤ evcDim C) {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C 𝒟) :
    Real.log (1 / (2 * (δ : ℝ))) / (4 * (ε : ℝ)) ≤ m := by
  obtain ⟨c₀, hc₀, c₁, hc₁, x₀, x₁, hagree, hdiff⟩ := exists_agree_disagree_of_two_le_evcDim hvc
  exact realizable_log_lower_bound_of_agree_disagree hc₀ hc₁ hagree hdiff hε h𝒟 hlearn

/-- **Combined realizable `Ω((d + log (1 / δ)) / ε)` sample-complexity lower bound**
([ShalevShwartzBenDavid2014, Theorem 6.8]): combining EHKV (`VCLowerBound`) with
`realizable_log_lower_bound_of_isRPACLearnerFor`, any class of finite VC dimension `d ≥ 2` requires
at least `(d + 16 log (1 / (2 δ))) / (128 ε)` examples for `ε ≤ 1 / 8` and `δ < 1 / 14`. -/
theorem realizable_lower_bound_of_isRPACLearnerFor.{u} {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) (hvc : 2 ≤ vcDim C) {m : ℕ}
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C 𝒟) :
    ((vcDim C : ℝ) + 16 * Real.log (1 / (2 * (δ : ℝ)))) / (128 * (ε : ℝ)) ≤ m := by
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  obtain ⟨W, hWcard, hW⟩ := exists_shattered_card_eq_vcDim hbdd (by omega)
  have hEHKV := card_le_of_isRPACLearnerFor hW hε hδ h𝒟 hlearn
  rw [hWcard] at hEHKV
  have hd2 : (2 : ℝ) ≤ vcDim C := by exact_mod_cast hvc
  have hdiv1 : (vcDim C : ℝ) / (64 * (ε : ℝ)) ≤ m := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hevc : (2 : ℕ∞) ≤ evcDim C := by
    have : (2 : ℕ) ≤ W.card := hWcard ▸ hvc
    exact (Nat.cast_le.mpr this).trans hW.card_le_evcDim
  have hdiv2 := realizable_log_lower_bound_of_isRPACLearnerFor hevc
    (hε.trans (by norm_num)) h𝒟 hlearn
  calc ((vcDim C : ℝ) + 16 * Real.log (1 / (2 * (δ : ℝ)))) / (128 * (ε : ℝ))
      = ((vcDim C : ℝ) / (64 * (ε : ℝ)) +
          Real.log (1 / (2 * (δ : ℝ))) / (4 * (ε : ℝ))) / 2 := by ring
    _ ≤ ((m : ℝ) + m) / 2 := by linarith
    _ = m := by ring

end RealizableLower

/-! ### Agnostic quantitative lower bounds -/

section AgnosticLower

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

open Cslib.Probability Cslib.Probability.PMF

private noncomputable def twoPointCoin (ε : ℝ) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) (b : Bool) :
    PMF Bool :=
  coin (if b then ⟨1 / 2 - 2 * ε, by linarith, by linarith⟩
    else ⟨1 / 2 + 2 * ε, by linarith, by linarith⟩)

private theorem error_twoPointMap_toReal {s : Type*} [Finite s] [Unique s] [MeasurableSpace s]
    [MeasurableSingletonClass s] (x₀' : s) {y₀ y₁ : Bool} (hdiff : y₀ ≠ y₁) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) (b : Bool) (h : s → Bool) :
    (error ((twoPointCoin ε hε0 hε8 b).map fun t => (x₀', if t then y₀ else y₁)).toMeasure
        h).toReal =
      if h x₀' ≠ (if b then y₁ else y₀) then 1 / 2 + 2 * ε else 1 / 2 - 2 * ε := by
  have := Fintype.ofFinite s
  let q := twoPointCoin ε hε0 hε8
  let f : Bool → s × Bool := fun t => (x₀', if t then y₀ else y₁)
  rw [error, PMF.toMeasure_apply_eq_toOuterMeasure,
    Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type, Fintype.sum_unique,
    show (default : s) = x₀' from Unique.eq_default x₀' |>.symm]
  simp only [Set.mem_ofPred_eq]
  have hD_true : ((q b).map f (x₀', y₀)).toReal = ((q b) true).toReal := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp only [f, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, true_and, hdiff, add_zero]
  have hD_false : ((q b).map f (x₀', y₁)).toReal = ((q b) false).toReal := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp only [f, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, true_and, hdiff.symm, zero_add]
  have hsum_y : (∑ y : Bool, if h x₀' ≠ y then ((q b).map f (x₀', y)).toReal else 0) =
      ((q b).map f (x₀', !(h x₀'))).toReal := by
    rw [Fintype.sum_bool]
    cases h x₀' <;> simp
  have hval_eq : ((q b).map f (x₀', !(h x₀'))).toReal =
      if h x₀' ≠ (if b then y₁ else y₀) then 1 / 2 + 2 * ε else 1 / 2 - 2 * ε := by
    have hc_cases : h x₀' = y₀ ∨ h x₀' = y₁ := by
      cases hh : h x₀' <;> cases h0 : y₀ <;> cases h1 : y₁ <;> simp_all
    rcases hc_cases with hval | hval
    · have hnot : (!(h x₀')) = y₁ := by cases h0 : y₀ <;> cases h1 : y₁ <;> simp_all
      rw [hnot, hD_false]
      cases b <;> simp [q, twoPointCoin, coin_apply_toReal, hval, hdiff] <;> ring
    · have hnot : (!(h x₀')) = y₀ := by cases h0 : y₀ <;> cases h1 : y₁ <;> simp_all
      rw [hnot, hD_true]
      cases b <;> simp [q, twoPointCoin, coin_apply_toReal, hval, hdiff.symm]
  convert hsum_y.trans hval_eq

private theorem optimalError_twoPointMap {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {C : ConceptClass α Bool} {c₀ c₁ : α → Bool}
    (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C) {x₀ : α} (hdiff : c₀ x₀ ≠ c₁ x₀) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε8 : ε ≤ 1 / 8) (b : Bool) :
    let s : Set α := {x₀}
    let _ : Finite s := (Set.finite_singleton x₀).to_subtype
    let _ : Countable s := inferInstance
    let x₀' : s := ⟨x₀, rfl⟩
    let _ : Unique s := ⟨⟨x₀'⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩
    optimalError ((twoPointCoin ε hε0 hε8 b).map
        fun t => (x₀', if t then c₀ x₀ else c₁ x₀)).toMeasure (restrictDomain C s) =
      ENNReal.ofReal (1 / 2 - 2 * ε) := by
  intro s _ _ x₀' _
  let D := (twoPointCoin ε hε0 hε8 b).map fun t => (x₀', if t then c₀ x₀ else c₁ x₀)
  let c : α → Bool := if b then c₁ else c₀
  have hc_mem : (fun x : s => c x) ∈ restrictDomain C s :=
    mem_restrictDomain.mpr ⟨c, by cases b <;> assumption, rfl⟩
  have hlt (h : s → Bool) : error D.toMeasure h < ⊤ :=
    (measure_mono (Set.subset_univ _)).trans_lt (by rw [measure_univ]; exact ENNReal.one_lt_top)
  have herr_c : error D.toMeasure (fun x : s => c x) = ENNReal.ofReal (1 / 2 - 2 * ε) := by
    rw [← ENNReal.ofReal_toReal (hlt _).ne,
      error_twoPointMap_toReal x₀' hdiff ε hε0 hε8 b]
    cases b <;> simp [c, x₀']
  refine le_antisymm ((iInf₂_le (fun x : s => c x) hc_mem).trans_eq herr_c)
    (le_iInf₂ fun h _ => ?_)
  rw [← ENNReal.ofReal_toReal (hlt h).ne, error_twoPointMap_toReal x₀' hdiff ε hε0 hε8 b]
  exact ENNReal.ofReal_le_ofReal (by split_ifs <;> linarith)

private theorem half_exp_le_one_sub_dist_twoPointCoin {m : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) :
    (1 / 2 : ℝ) * Real.exp (-88 * m * ε ^ 2) ≤
      1 - dist (iid (twoPointCoin ε hε0 hε8 false) m) (iid (twoPointCoin ε hε0 hε8 true) m) := by
  let q := twoPointCoin ε hε0 hε8
  have hsupp_q : (q false).support ⊆ (q true).support := fun t _ => by
    dsimp only [q, twoPointCoin]
    exact mem_support_coin_of_Ioo (by simp; linarith) (by simp; linarith) t
  have hkl_coin : (klDiv (q false).toMeasure (q true).toMeasure).toReal ≤ 88 * ε ^ 2 := by
    dsimp only [q, twoPointCoin]
    have h := toReal_klDiv_coin_perturbed_le_quarter (δ := -2 * ε)
      (by rw [abs_of_nonpos (by linarith)]; linarith)
      ⟨1 / 2 + 2 * ε, by linarith, by linarith⟩ ⟨1 / 2 - 2 * ε, by linarith, by linarith⟩
      (by dsimp; ring) (by dsimp; ring)
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      h.trans_eq (show 22 * (-2 * ε) ^ 2 = 88 * ε ^ 2 by ring)
  have hkl_iid :
      (klDiv (iid (q false) m).toMeasure (iid (q true) m).toMeasure).toReal ≤ 88 * m * ε ^ 2 := by
    rw [toReal_klDiv_iid hsupp_q m]
    calc (m : ℝ) * (klDiv (q false).toMeasure (q true).toMeasure).toReal
        ≤ (m : ℝ) * (88 * ε ^ 2) := by gcongr
      _ = 88 * m * ε ^ 2 := by ring
  calc (1 / 2 : ℝ) * Real.exp (-88 * m * ε ^ 2)
      ≤ (1 / 2 : ℝ) * Real.exp
          (-(klDiv (iid (q false) m).toMeasure (iid (q true) m).toMeasure).toReal) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ ≤ 1 - dist (iid (q false) m) (iid (q true) m) :=
        one_sub_dist_ge_half_exp_neg_klDiv (support_iid_subset hsupp_q m)

private theorem agnostic_log_det_ge {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} {c₀ c₁ : α → Bool}
    (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C) {x₀ : α} (hdiff : c₀ x₀ ≠ c₁ x₀) {m : ℕ}
    {ε : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8) :
    let s : Set α := {x₀}
    let _ : Finite s := (Set.finite_singleton x₀).to_subtype
    let _ : Countable s := inferInstance
    let x₀' : s := ⟨x₀, rfl⟩
    let _ : Unique s := ⟨⟨x₀'⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩
    let D : Bool → PMF (s × Bool) := fun b =>
      (twoPointCoin (ε : ℝ) (NNReal.coe_nonneg _) hε b).map
        fun t => (x₀', if t then c₀ x₀ else c₁ x₀)
    ∀ A : Learner s Bool m,
      (1 / 2 : ℝ) * Real.exp (-88 * m * (ε : ℝ) ^ 2) ≤
        ∑ b : Bool, ((Measure.pi fun _ : Fin m => (D b).toMeasure)
          {S | optimalError (D b).toMeasure (restrictDomain C s) + ε.val <
            error (D b).toMeasure (A S)}).toReal := by
  intro s _ _ x₀' _ D A
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  let q := twoPointCoin (ε : ℝ) hε0.le hε
  let f : Bool → s × Bool := fun t => (x₀', if t then c₀ x₀ else c₁ x₀)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hsnd := congrArg Prod.snd hab
    dsimp only [f] at hsnd
    cases a <;> cases b <;> simp_all
  let g : (Fin m → Bool) → (Fin m → s × Bool) := fun bits i => f (bits i)
  have hg_emb : MeasurableEmbedding g := MeasurableEmbedding.of_countable fun x y hxy =>
    funext fun i => hf_inj (congrFun hxy i)
  let L : Bool → (Fin m → Bool) → ℝ := fun b bits =>
    if A (g bits) x₀' ≠ (if b then c₁ x₀ else c₀ x₀) then 1 else 0
  have hlecam := leCam_add_ge (iid (q false) m) (iid (q true) m)
    (L₀ := L false) (L₁ := L true) (sep := 1)
    (fun _ => by dsimp [L]; split_ifs <;> positivity)
    (fun _ => by dsimp [L]; split_ifs <;> positivity)
    (fun bits => by
      dsimp [L]
      by_cases h0 : A (g bits) x₀' = c₀ x₀
      · simp [h0, hdiff]
      · simp [h0]; split_ifs <;> norm_num)
  have hlhs := half_exp_le_one_sub_dist_twoPointCoin (m := m) hε0.le hε
  have hfail (b : Bool) :
      ∑ bits : Fin m → Bool, ((iid (q b) m) bits).toReal * L b bits ≤
        ((Measure.pi fun _ : Fin m => (D b).toMeasure)
          {S | optimalError (D b).toMeasure (restrictDomain C s) + ε.val <
            error (D b).toMeasure (A S)}).toReal := by
    have hpi_eq : (Measure.pi fun _ : Fin m => (D b).toMeasure) =
        (iid (q b) m).toMeasure.map g := by
      rw [← toMeasure_pi, ← iid_eq_pi, iid_map, PMF.toMeasure_map _ _ (measurable_of_countable _)]
    rw [hpi_eq, hg_emb.map_apply, PMF.toMeasure_apply_eq_toOuterMeasure,
      Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_le_sum fun bits _ => ?_
    have hmem_iff : A (g bits) x₀' ≠ (if b then c₁ x₀ else c₀ x₀) →
        g bits ∈ {S | optimalError (D b).toMeasure (restrictDomain C s) + ε.val <
          error (D b).toMeasure (A S)} := by
      intro hmiss
      have hlt : error (D b).toMeasure (A (g bits)) < ⊤ :=
        (measure_mono (Set.subset_univ _)).trans_lt (by rw [measure_univ]; exact ENNReal.one_lt_top)
      rw [Set.mem_ofPred_eq, optimalError_twoPointMap hc₀ hc₁ hdiff (ε : ℝ) hε0.le hε b,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by linarith) (by positivity),
        ← ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_lt_ofReal_iff (by
          rw [error_twoPointMap_toReal x₀' hdiff (ε : ℝ) hε0.le hε b]; split_ifs <;> linarith),
        error_twoPointMap_toReal x₀' hdiff (ε : ℝ) hε0.le hε b, ite_eq_left hmiss]
      linarith
    by_cases hmiss : A (g bits) x₀' ≠ (if b then c₁ x₀ else c₀ x₀)
    · rw [ite_eq_left (Set.mem_preimage.mpr (hmem_iff hmiss))]
      simp only [L, ite_eq_left hmiss, mul_one, le_refl]
    · simp only [L, ite_eq_right hmiss, mul_zero]
      split_ifs <;> positivity
  rw [Fintype.sum_bool, one_mul] at *
  linarith [hlecam, hlhs, hfail false, hfail true]

/-- **Agnostic `Ω(log (1 / δ) / ε²)` lower bound**: whenever `1 ≤ evcDim C`, every randomized
agnostic `(ε, δ)`-PAC learner for `C` with `ε ≤ 1 / 8` requires at least
`log (1 / (4 δ)) / (88 ε²)` samples, proved via Le Cam's method and Bretagnolle–Huber on a
single shattered point labeled with `1/2 ± 2ε` coins. -/
theorem agnostic_log_lower_bound_of_isRPACLearnerFor.{u} {C : ConceptClass α Bool}
    (hvc : 1 ≤ evcDim C) {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    Real.log (1 / (4 * (δ : ℝ))) / (88 * (ε : ℝ) ^ 2) ≤ m := by
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  have hδ0 : (0 : ℝ) < δ := NNReal.coe_pos.2 δ.property.1
  obtain ⟨c₀, hc₀, c₁, hc₁, x₀, hdiff⟩ := exists_disagree_of_one_le_evcDim hvc
  let s : Set α := {x₀}
  have : Finite s := (Set.finite_singleton x₀).to_subtype
  have : Countable s := inferInstance
  let x₀' : s := ⟨x₀, rfl⟩
  let _ : Unique s := ⟨⟨x₀'⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
  let hlearn' : IsRPACLearnerFor.{_, _, u} m ε δ (restrictDomain C s) Set.univ :=
    hlearn.restrictDomain fun _ _ => Set.mem_univ _
  let D : Bool → PMF (s × Bool) := fun b =>
    (twoPointCoin (ε : ℝ) hε0.le hε b).map fun t => (x₀', if t then c₀ x₀ else c₁ x₀)
  have hprob := le_card_mul_delta_of_isRPACLearnerFor hlearn' (fun b => (D b).toMeasure)
    (fun _ => Set.mem_univ _) (agnostic_log_det_ge hc₀ hc₁ hdiff hε)
  rw [Fintype.card_bool] at hprob
  norm_num at hprob
  have hexp_le : Real.exp (-88 * m * (ε : ℝ) ^ 2) ≤ 4 * (δ : ℝ) := by
    rw [show -(88 * (m : ℝ) * (ε : ℝ) ^ 2) = -88 * m * (ε : ℝ) ^ 2 by ring] at hprob
    linarith
  have hlog : Real.log (1 / (4 * (δ : ℝ))) ≤ 88 * m * (ε : ℝ) ^ 2 := by
    have h1 := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

section HypercubeAssouad

open Cslib.Probability Cslib.Probability.PMF

private noncomputable def agnosticHypercube {U : Type*} [Fintype U] [Nonempty U] (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) (v : U → Bool) : PMF (U × Bool) :=
  let pPlus : I := ⟨1 / 2 + 2 * ε, by linarith, by linarith⟩
  let pMinus : I := ⟨1 / 2 - 2 * ε, by linarith, by linarith⟩
  (PMF.uniformOfFintype U).bind fun u =>
    (coin (if v u then pPlus else pMinus)).map fun y => (u, y)

private theorem agnosticHypercube_apply_toReal {U : Type*} [Fintype U] [Nonempty U]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) (v : U → Bool) (u : U) (y : Bool) :
    ((agnosticHypercube ε hε0 hε8 v) (u, y)).toReal =
      (Fintype.card U : ℝ)⁻¹ * (if y = v u then 1 / 2 + 2 * ε else 1 / 2 - 2 * ε) := by
  classical
  dsimp only [agnosticHypercube]
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single u]
  · simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, PMF.map_apply, tsum_fintype, Fintype.sum_bool, Prod.mk.injEq,
      true_and, mul_ite]
    cases y <;> cases hv : v u <;> simp [coin_apply_toReal] <;> ring
  · intro u' _ hu'
    rw [PMF.map_apply]
    simp [hu'.symm]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

private theorem support_agnosticHypercube_subset {U : Type*} [Fintype U] [Nonempty U]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) (v w : U → Bool) :
    (agnosticHypercube ε hε0 hε8 v).support ⊆ (agnosticHypercube ε hε0 hε8 w).support := by
  rintro ⟨u, y⟩ _
  rw [PMF.mem_support_iff]
  intro hzero
  have hpos : 0 < ((agnosticHypercube ε hε0 hε8 w) (u, y)).toReal := by
    rw [agnosticHypercube_apply_toReal]
    have hcard : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
    split_ifs <;> exact mul_pos (inv_pos.mpr hcard) (by linarith)
  simp [hzero] at hpos

private theorem error_agnosticHypercube_toReal {U : Type*} [Fintype U] [Nonempty U]
    [MeasurableSpace U] [MeasurableSingletonClass U] (ε : ℝ) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8)
    (v h : U → Bool) :
    (error (agnosticHypercube ε hε0 hε8 v).toMeasure h).toReal =
      (1 / 2 - 2 * ε) + (4 * ε / Fintype.card U) * ∑ u : U, (if h u ≠ v u then (1 : ℝ) else 0) := by
  classical
  have : Countable U := Finite.to_countable
  rw [error, PMF.toMeasure_apply_eq_toOuterMeasure, Probability.PMF.toOuterMeasure_apply_toReal,
    Fintype.sum_prod_type]
  simp only [Set.mem_ofPred_eq]
  trans ∑ u : U, ((Fintype.card U : ℝ)⁻¹ * (1 / 2 - 2 * ε) +
      (4 * ε / Fintype.card U) * (if h u ≠ v u then (1 : ℝ) else 0))
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_bool]
    by_cases hh : h u = true <;> by_cases hv : v u = true <;>
      simp [agnosticHypercube_apply_toReal ε hε0 hε8 v u, hh, hv] <;> ring
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

private theorem optimalError_agnosticHypercube {U : Type*} [Fintype U] [Nonempty U]
    [MeasurableSpace U] [MeasurableSingletonClass U] {C : ConceptClass U Bool}
    (hU : SetShatters C Set.univ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) (v : U → Bool) :
    optimalError (agnosticHypercube ε hε0 hε8 v).toMeasure C = ENNReal.ofReal (1 / 2 - 2 * ε) := by
  classical
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_eq_of_setShatters hU v
  have hlt (h : U → Bool) : error (agnosticHypercube ε hε0 hε8 v).toMeasure h < ⊤ :=
    (measure_mono (Set.subset_univ _)).trans_lt (by rw [measure_univ]; exact ENNReal.one_lt_top)
  have herr_c : error (agnosticHypercube ε hε0 hε8 v).toMeasure c =
      ENNReal.ofReal (1 / 2 - 2 * ε) := by
    rw [← ENNReal.ofReal_toReal (hlt c).ne, error_agnosticHypercube_toReal]
    have hzero : ∑ u : U, (if c u ≠ v u then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun u _ => by simp [hc_eq u (Set.mem_univ u)]
    rw [hzero, mul_zero, add_zero]
  refine le_antisymm ((iInf₂_le c hc_mem).trans_eq herr_c) (le_iInf₂ fun h _ => ?_)
  rw [← ENNReal.ofReal_toReal (hlt h).ne, error_agnosticHypercube_toReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnn : 0 ≤ (4 * ε / Fintype.card U) * ∑ u : U, (if h u ≠ v u then (1 : ℝ) else 0) :=
    mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  linarith

private theorem toReal_klDiv_agnosticHypercube_edge {U : Type*} [Fintype U] [Nonempty U]
    [DecidableEq U] [MeasurableSpace U] [MeasurableSingletonClass U] {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε8 : ε ≤ 1 / 8) (v : U → Bool) (u₀ : U) :
    (klDiv (agnosticHypercube ε hε0 hε8 v).toMeasure
        (agnosticHypercube ε hε0 hε8 (Function.update v u₀ (!v u₀))).toMeasure).toReal ≤
      88 * ε ^ 2 / Fintype.card U := by
  classical
  let w := Function.update v u₀ (!v u₀)
  have hsupp := support_agnosticHypercube_subset hε0 hε8 v w
  rw [toReal_klDiv_toMeasure hsupp, Fintype.sum_prod_type, Finset.sum_eq_single u₀]
  · let pPlus : I := ⟨1 / 2 + 2 * ε, by linarith, by linarith⟩
    let pMinus : I := ⟨1 / 2 - 2 * ε, by linarith, by linarith⟩
    let c₀ := coin (if v u₀ then pPlus else pMinus)
    let c₁ := coin (if !v u₀ then pPlus else pMinus)
    have hterm (y : Bool) :
        ((agnosticHypercube ε hε0 hε8 v) (u₀, y)).toReal *
            Real.log (((agnosticHypercube ε hε0 hε8 v) (u₀, y)).toReal /
              ((agnosticHypercube ε hε0 hε8 w) (u₀, y)).toReal) =
          (Fintype.card U : ℝ)⁻¹ * ((c₀ y).toReal * Real.log ((c₀ y).toReal / (c₁ y).toReal)) := by
      have hcard_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
      have hcard_ne : (Fintype.card U : ℝ)⁻¹ ≠ 0 := (inv_pos.mpr hcard_pos).ne'
      have hc0_eq : ((agnosticHypercube ε hε0 hε8 v) (u₀, y)).toReal =
          (Fintype.card U : ℝ)⁻¹ * (c₀ y).toReal := by
        rw [agnosticHypercube_apply_toReal]
        cases y <;> cases hv : v u₀ <;>
          simp [c₀, hv, coin_apply_toReal, pPlus, pMinus] <;> linarith
      have hc1_eq : ((agnosticHypercube ε hε0 hε8 w) (u₀, y)).toReal =
          (Fintype.card U : ℝ)⁻¹ * (c₁ y).toReal := by
        rw [agnosticHypercube_apply_toReal]
        cases y <;> cases hv : v u₀ <;>
          simp [w, c₁, hv, coin_apply_toReal, pPlus, pMinus] <;> linarith
      rw [hc0_eq, hc1_eq, mul_div_mul_left _ _ hcard_ne, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsupp_c : c₀.support ⊆ c₁.support := fun b _ =>
      mem_support_coin_of_Ioo (by cases hv : !v u₀ <;> simp [pPlus, pMinus] <;> linarith)
        (by cases hv : !v u₀ <;> simp [pPlus, pMinus] <;> linarith) b
    rw [← toReal_klDiv_toMeasure hsupp_c]
    have hkl : (klDiv c₀.toMeasure c₁.toMeasure).toReal ≤ 88 * ε ^ 2 := by
      cases hv : v u₀
      · have h := toReal_klDiv_coin_perturbed_le_quarter (δ := 2 * ε)
          (by rw [abs_of_nonneg (by positivity)]; linarith) pMinus pPlus
          (by simp [pMinus]) (by simp [pPlus])
        simpa only [c₀, c₁, hv, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          show 22 * (2 * ε) ^ 2 = 88 * ε ^ 2 by ring] using h
      · have h := toReal_klDiv_coin_perturbed_le_quarter (δ := -2 * ε)
          (by rw [abs_of_nonpos (by linarith)]; linarith) pPlus pMinus
          (by simp [pPlus]) (by simp [pMinus]; ring)
        simpa only [c₀, c₁, hv, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
          show 22 * (-2 * ε) ^ 2 = 88 * ε ^ 2 by ring] using h
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hkl (inv_nonneg.mpr (Nat.cast_nonneg _))
  · intro u _ hu
    refine Finset.sum_eq_zero fun y _ => ?_
    have hw : w u = v u := Function.update_of_ne hu _ _
    have hdiv : ((agnosticHypercube ε hε0 hε8 v) (u, y)).toReal /
        ((agnosticHypercube ε hε0 hε8 w) (u, y)).toReal = 1 := by
      rw [agnosticHypercube_apply_toReal, agnosticHypercube_apply_toReal, hw, div_self]
      have hcard_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
      split_ifs <;> exact (mul_pos (inv_pos.mpr hcard_pos) (by linarith)).ne'
    rw [hdiv, Real.log_one, mul_zero]
  · intro hu
    exact absurd (Finset.mem_univ u₀) hu

private noncomputable def hypercubeCoordLoss {U : Type*} [Fintype U] (ε : ℝ) (u : U)
    (h v : U → Bool) : ℝ :=
  if h u ≠ v u then 4 * ε / Fintype.card U else 0

private noncomputable def hypercubeLoss {U : Type*} [Fintype U] (ε : ℝ) (h v : U → Bool) : ℝ :=
  ∑ u : U, hypercubeCoordLoss ε u h v

private theorem hypercubeLoss_eq {U : Type*} [Fintype U] (ε : ℝ) (h v : U → Bool) :
    hypercubeLoss ε h v =
      (4 * ε / Fintype.card U) * ∑ u : U, (if h u ≠ v u then (1 : ℝ) else 0) := by
  simp only [hypercubeLoss, hypercubeCoordLoss]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring

private theorem hypercubeLoss_le {U : Type*} [Fintype U] [Nonempty U] {ε : ℝ} (hε0 : 0 ≤ ε)
    (h v : U → Bool) :
    hypercubeLoss ε h v ≤ ε + 3 * ε * (if ε < hypercubeLoss ε h v then 1 else 0) := by
  have hle4 : hypercubeLoss ε h v ≤ 4 * ε := by
    rw [hypercubeLoss_eq]
    calc (4 * ε / Fintype.card U) * ∑ u : U, (if h u ≠ v u then (1 : ℝ) else 0)
        ≤ (4 * ε / Fintype.card U) * Fintype.card U := by
          gcongr
          calc ∑ u : U, (if h u ≠ v u then (1 : ℝ) else 0)
              ≤ ∑ _u : U, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
            _ = Fintype.card U := by simp
      _ = 4 * ε := by
          have hcard_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp
  split_ifs <;> linarith

private theorem agnostic_shattered_lhs_ge {U : Type*} [Fintype U] [Nonempty U] [DecidableEq U]
    [MeasurableSpace U] [MeasurableSingletonClass U] {m : ℕ} {ε : Set.Ioo (0 : ℝ≥0) 1}
    (hε : (ε : ℝ) ≤ 1 / 8) (hlt_m : (m : ℝ) < (Fintype.card U : ℝ) / (704 * (ε : ℝ) ^ 2)) :
    let P := agnosticHypercube (ε : ℝ) (NNReal.coe_nonneg _) hε
    (3 / 2 : ℝ) * (ε : ℝ) ≤
      ((4 * (ε : ℝ) / Fintype.card U) / 2) * ∑ u : U,
        (1 - (Fintype.card (U → Bool) : ℝ)⁻¹ *
          ∑ v : U → Bool, dist (iid (P v) m) (iid (P (Function.update v u (!v u))) m)) := by
  intro P
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  have hedge (v : U → Bool) (u : U) :
      dist (iid (P v) m) (iid (P (Function.update v u (!v u))) m) ≤ (1 / 4 : ℝ) := by
    have hsupp := support_agnosticHypercube_subset hε0.le hε v (Function.update v u (!v u))
    refine (dist_iid_le_sqrt_mul_klDiv_div_two hsupp m).trans ?_
    have hkl : (klDiv (P v).toMeasure
        (P (Function.update v u (!v u))).toMeasure).toReal ≤ 88 * (ε : ℝ) ^ 2 / Fintype.card U :=
      toReal_klDiv_agnosticHypercube_edge hε0.le hε v u
    have harg : (m : ℝ) * (klDiv (P v).toMeasure
        (P (Function.update v u (!v u))).toMeasure).toReal / 2 ≤ 1 / 16 := by
      calc (m : ℝ) * (klDiv (P v).toMeasure
            (P (Function.update v u (!v u))).toMeasure).toReal / 2
          ≤ (m : ℝ) * (88 * (ε : ℝ) ^ 2 / Fintype.card U) / 2 := by gcongr
        _ = 44 * (ε : ℝ) ^ 2 / Fintype.card U * (m : ℝ) := by ring
        _ ≤ 44 * (ε : ℝ) ^ 2 / Fintype.card U * ((Fintype.card U : ℝ) / (704 * (ε : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hlt_m.le (by positivity)
        _ = 1 / 16 := by
            have hcard_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            field_simp
            norm_num
    refine (Real.sqrt_le_sqrt harg).trans_eq ?_
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hterm (u : U) : (3 / 4 : ℝ) ≤
      1 - (Fintype.card (U → Bool) : ℝ)⁻¹ *
        ∑ v : U → Bool, dist (iid (P v) m) (iid (P (Function.update v u (!v u))) m) := by
    have hsum_le : ∑ v : U → Bool,
        dist (iid (P v) m) (iid (P (Function.update v u (!v u))) m) ≤
        (Fintype.card (U → Bool) : ℝ) * (1 / 4 : ℝ) := by
      calc _ ≤ ∑ _v : U → Bool, (1 / 4 : ℝ) := Finset.sum_le_sum fun v _ => hedge v u
        _ = (Fintype.card (U → Bool) : ℝ) * (1 / 4 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < Fintype.card (U → Bool) := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith [mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le),
      inv_mul_cancel₀ hcard_pos.ne']
  calc (3 / 2 : ℝ) * (ε : ℝ)
      = ((4 * (ε : ℝ) / Fintype.card U) / 2) * (Fintype.card U * (3 / 4 : ℝ)) := by
        have hcard_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp
    _ ≤ ((4 * (ε : ℝ) / Fintype.card U) / 2) * ∑ _u : U, (3 / 4 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hterm u) (by positivity)

private theorem hypercubeLoss_fail_eq {U : Type*} [Fintype U] [Nonempty U]
    [MeasurableSpace U] [MeasurableSingletonClass U] {C : ConceptClass U Bool}
    (hU : SetShatters C Set.univ) {m : ℕ} {ε : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8)
    (A : Learner U Bool m) (v : U → Bool) :
    let P := agnosticHypercube (ε : ℝ) (NNReal.coe_nonneg _) hε
    (∑ S : LabeledSample U Bool m, ((iid (P v) m) S).toReal *
        (if (ε : ℝ) < hypercubeLoss (ε : ℝ) (A S) v then 1 else 0)) =
      ((Measure.pi fun _ : Fin m => (P v).toMeasure)
        {S | optimalError (P v).toMeasure C + ε.val < error (P v).toMeasure (A S)}).toReal := by
  intro P
  have : Countable (LabeledSample U Bool m) := Finite.to_countable
  rw [← toMeasure_pi, ← iid_eq_pi, PMF.toMeasure_apply_eq_toOuterMeasure,
    Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun S _ => ?_
  have herr_lt : error (P v).toMeasure (A S) < ⊤ :=
    (measure_mono (Set.subset_univ _)).trans_lt (by rw [measure_univ]; exact ENNReal.one_lt_top)
  have herr_pos : 0 < (error (P v).toMeasure (A S)).toReal := by
    rw [error_agnosticHypercube_toReal]
    have hnonneg : 0 ≤ (4 * (ε : ℝ) / Fintype.card U) *
        ∑ u : U, (if A S u ≠ v u then (1 : ℝ) else 0) := by positivity
    linarith
  have hequiv : (ε : ℝ) < hypercubeLoss (ε : ℝ) (A S) v ↔
      optimalError (P v).toMeasure C + ε.val < error (P v).toMeasure (A S) := by
    rw [optimalError_agnosticHypercube hU, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (by linarith) (by positivity), ← ENNReal.ofReal_toReal herr_lt.ne,
      ENNReal.ofReal_lt_ofReal_iff herr_pos, error_agnosticHypercube_toReal, hypercubeLoss_eq]
    constructor <;> intro h <;> linarith
  by_cases hcond : (ε : ℝ) < hypercubeLoss (ε : ℝ) (A S) v
  · have hcond' : S ∈ {S | optimalError (P v).toMeasure C + ε.val <
        error (P v).toMeasure (A S)} := hequiv.mp hcond
    rw [ite_eq_left hcond, ite_eq_left hcond', mul_one]
  · have hcond' : S ∉ {S | optimalError (P v).toMeasure C + ε.val <
        error (P v).toMeasure (A S)} := fun hm => hcond (hequiv.mpr hm)
    rw [ite_eq_right hcond, ite_eq_right hcond', mul_zero]

private theorem agnostic_shattered_rhs_le {U : Type*} [Fintype U] [Nonempty U] [DecidableEq U]
    [MeasurableSpace U] [MeasurableSingletonClass U] {C : ConceptClass U Bool}
    (hU : SetShatters C Set.univ) {m : ℕ} {ε : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8)
    (A : Learner U Bool m) :
    let P := agnosticHypercube (ε : ℝ) (NNReal.coe_nonneg _) hε
    (Fintype.card (U → Bool) : ℝ)⁻¹ *
      ∑ v : U → Bool, ∑ S : LabeledSample U Bool m,
        ((iid (P v) m) S).toReal * hypercubeLoss (ε : ℝ) (A S) v ≤
      (ε : ℝ) + 3 * (ε : ℝ) * ((Fintype.card (U → Bool) : ℝ)⁻¹ *
        ∑ v : U → Bool, ((Measure.pi fun _ : Fin m => (P v).toMeasure)
          {S | optimalError (P v).toMeasure C + ε.val < error (P v).toMeasure (A S)}).toReal) := by
  intro P
  have hpt (v : U → Bool) :
      ∑ S : LabeledSample U Bool m,
          ((iid (P v) m) S).toReal * hypercubeLoss (ε : ℝ) (A S) v ≤
        (ε : ℝ) + 3 * (ε : ℝ) * ((Measure.pi fun _ : Fin m => (P v).toMeasure)
          {S | optimalError (P v).toMeasure C + ε.val < error (P v).toMeasure (A S)}).toReal := by
    rw [← hypercubeLoss_fail_eq hU hε A v]
    calc ∑ S, ((iid (P v) m) S).toReal * hypercubeLoss (ε : ℝ) (A S) v
        ≤ ∑ S, ((iid (P v) m) S).toReal *
            ((ε : ℝ) + 3 * (ε : ℝ) *
              (if (ε : ℝ) < hypercubeLoss (ε : ℝ) (A S) v then 1 else 0)) :=
          Finset.sum_le_sum fun S _ =>
            mul_le_mul_of_nonneg_left (hypercubeLoss_le (NNReal.coe_nonneg _) (A S) v)
              ENNReal.toReal_nonneg
      _ = (∑ S, ((iid (P v) m) S).toReal) * (ε : ℝ) +
            3 * (ε : ℝ) * ∑ S, ((iid (P v) m) S).toReal *
              (if (ε : ℝ) < hypercubeLoss (ε : ℝ) (A S) v then 1 else 0) := by
          trans ∑ S : LabeledSample U Bool m,
            (((iid (P v) m) S).toReal * (ε : ℝ) +
              (3 * (ε : ℝ)) * (((iid (P v) m) S).toReal *
                (if (ε : ℝ) < hypercubeLoss (ε : ℝ) (A S) v then 1 else 0)))
          · exact Finset.sum_congr rfl fun S _ => by ring
          · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = (ε : ℝ) + 3 * (ε : ℝ) * ∑ S, ((iid (P v) m) S).toReal *
            (if (ε : ℝ) < hypercubeLoss (ε : ℝ) (A S) v then 1 else 0) := by
          rw [sum_toReal, one_mul]
  have hcard_pos : (0 : ℝ) < Fintype.card (U → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  calc (Fintype.card (U → Bool) : ℝ)⁻¹ *
        ∑ v : U → Bool, ∑ S, ((iid (P v) m) S).toReal * hypercubeLoss (ε : ℝ) (A S) v
      ≤ (Fintype.card (U → Bool) : ℝ)⁻¹ * ∑ v : U → Bool,
          ((ε : ℝ) + 3 * (ε : ℝ) * ((Measure.pi fun _ : Fin m => (P v).toMeasure)
            {S | optimalError (P v).toMeasure C + ε.val < error (P v).toMeasure (A S)}).toReal) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hpt v)
          (inv_nonneg.mpr hcard_pos.le)
    _ = (ε : ℝ) + 3 * (ε : ℝ) * ((Fintype.card (U → Bool) : ℝ)⁻¹ *
          ∑ v : U → Bool, ((Measure.pi fun _ : Fin m => (P v).toMeasure)
            {S | optimalError (P v).toMeasure C + ε.val <
              error (P v).toMeasure (A S)}).toReal) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, mul_add, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
        ring

private theorem agnostic_shattered_det_avg_ge {U : Type*} [Fintype U] [Nonempty U] [DecidableEq U]
    [MeasurableSpace U] [MeasurableSingletonClass U] {C : ConceptClass U Bool}
    (hU : SetShatters C Set.univ) {m : ℕ} {ε : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8)
    (hlt_m : (m : ℝ) < (Fintype.card U : ℝ) / (704 * (ε : ℝ) ^ 2)) (A : Learner U Bool m) :
    (Fintype.card (U → Bool) : ℝ) * (1 / 6 : ℝ) ≤
      ∑ v : U → Bool,
        ((Measure.pi fun _ : Fin m => (agnosticHypercube (ε : ℝ)
            (NNReal.coe_nonneg _) hε v).toMeasure)
          {S | optimalError (agnosticHypercube (ε : ℝ) (NNReal.coe_nonneg _) hε v).toMeasure C +
            ε.val < error (agnosticHypercube (ε : ℝ)
              (NNReal.coe_nonneg _) hε v).toMeasure (A S)}).toReal := by
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  let P : (U → Bool) → PMF (U × Bool) := agnosticHypercube (ε : ℝ) hε0.le hε
  have hass := assouad_avg_ge (fun v => iid (P v) m)
    (coordLoss := hypercubeCoordLoss (ε : ℝ)) (loss := hypercubeLoss (ε : ℝ))
    (sep := 4 * (ε : ℝ) / Fintype.card U)
    (fun _ _ _ => by dsimp [hypercubeCoordLoss]; split_ifs <;> positivity)
    (fun _ _ => le_rfl)
    (fun u h v => by
      dsimp [hypercubeCoordLoss]
      cases hhu : h u <;> cases hvu : v u <;> simp [Function.update_self])
    A
  have hcomb := (agnostic_shattered_lhs_ge hε hlt_m).trans
    (hass.trans (agnostic_shattered_rhs_le hU hε A))
  have havg : (1 / 6 : ℝ) ≤ (Fintype.card (U → Bool) : ℝ)⁻¹ *
      ∑ v : U → Bool, ((Measure.pi fun _ : Fin m => (P v).toMeasure)
        {S | optimalError (P v).toMeasure C + ε.val < error (P v).toMeasure (A S)}).toReal :=
    (mul_le_mul_iff_right₀ (by positivity : 0 < 3 * (ε : ℝ))).mp (by linarith)
  have hcard_pos : (0 : ℝ) < Fintype.card (U → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  calc (Fintype.card (U → Bool) : ℝ) * (1 / 6 : ℝ)
      ≤ (Fintype.card (U → Bool) : ℝ) * ((Fintype.card (U → Bool) : ℝ)⁻¹ *
          ∑ v : U → Bool, ((Measure.pi fun _ : Fin m => (P v).toMeasure)
            {S | optimalError (P v).toMeasure C + ε.val < error (P v).toMeasure (A S)}).toReal) :=
        mul_le_mul_of_nonneg_left havg hcard_pos.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]

end HypercubeAssouad

/-- **Agnostic `Ω(d / ε²)` lower bound on any finite shattered set**
([ShalevShwartzBenDavid2014, Theorem 6.8 & Section 28.2]): if `C` shatters `W : Finset α`, then
every randomized agnostic `(ε, δ)`-PAC learner with `ε ≤ 1 / 8` and `δ < 1 / 6` uses at least
`W.card / (704 ε²)` examples, proved on the `1/2 ± 2ε` hypercube construction via `assouad_avg_ge`
and Pinsker's inequality. -/
theorem agnostic_shattered_lower_bound_of_isRPACLearnerFor.{u} {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W) {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 6)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    (W.card : ℝ) / (704 * (ε : ℝ) ^ 2) ≤ m := by
  classical
  by_cases hW0 : W.card = 0
  · rw [hW0, Nat.cast_zero, zero_div]
    exact m.cast_nonneg
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  by_contra hlt_m
  rw [not_le] at hlt_m
  let U : Type _ := ↥(W : Set α)
  let _ : Nonempty U := ⟨⟨(Finset.card_pos.mp (Nat.pos_of_ne_zero hW0)).choose,
    (Finset.card_pos.mp (Nat.pos_of_ne_zero hW0)).choose_spec⟩⟩
  have : Countable U := Finite.to_countable
  have hcard_U : Fintype.card U = W.card := Fintype.card_coe W
  rw [← hcard_U] at hlt_m
  have hlearn' : IsRPACLearnerFor.{_, _, u} m ε δ (restrictDomain C ↑W) Set.univ :=
    hlearn.restrictDomain fun _ _ => Set.mem_univ _
  have hU : SetShatters (restrictDomain C ↑W) Set.univ := hW.restrictDomain
  have hprob := le_card_mul_delta_of_isRPACLearnerFor hlearn'
    (fun v : U → Bool => (agnosticHypercube (ε : ℝ) hε0.le hε v).toMeasure)
    (fun _ => Set.mem_univ _) (agnostic_shattered_det_avg_ge hU hε hlt_m)
  have hcard_pos : (0 : ℝ) < Fintype.card (U → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hdelta_ge : (1 / 6 : ℝ) ≤ (δ : ℝ) := (mul_le_mul_iff_right₀ hcard_pos).mp hprob
  exact absurd hdelta_ge (not_le.mpr hδ)

/-- **Agnostic `Ω(vcDim C / ε²)` lower bound**: every randomized agnostic `(ε, δ)`-PAC learner
for a class of finite VC dimension with `ε ≤ 1 / 8` and `δ < 1 / 6` uses at least
`vcDim C / (704 ε²)` examples. -/
theorem agnostic_vcDim_lower_bound_of_isRPACLearnerFor.{u} {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 6)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    (vcDim C : ℝ) / (704 * (ε : ℝ) ^ 2) ≤ m := by
  rcases Nat.eq_zero_or_pos (vcDim C) with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_div]
    exact m.cast_nonneg
  obtain ⟨W, hWcard, hW⟩ := exists_shattered_card_eq_vcDim hbdd hpos
  simpa only [hWcard] using agnostic_shattered_lower_bound_of_isRPACLearnerFor hW hε hδ hlearn

/-- **Combined agnostic `Ω((d + log (1 / δ)) / ε²)` lower bound**
([ShalevShwartzBenDavid2014, Theorem 6.8]): for any class of finite VC dimension `d ≥ 1`, every
randomized agnostic `(ε, δ)`-PAC learner with `ε ≤ 1 / 8` and `δ < 1 / 6` uses at least
`(d + 8 log (1 / (4 δ))) / (1408 ε²)` examples. -/
theorem agnostic_lower_bound_of_isRPACLearnerFor.{u} {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) (hvc : 1 ≤ vcDim C) {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 6)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    ((vcDim C : ℝ) + 8 * Real.log (1 / (4 * (δ : ℝ)))) / (1408 * (ε : ℝ) ^ 2) ≤ m := by
  obtain ⟨W, hWcard, hW⟩ := exists_shattered_card_eq_vcDim hbdd hvc
  have hevc : (1 : ℕ∞) ≤ evcDim C := by
    have : 1 ≤ W.card := hWcard ▸ hvc
    exact (Nat.cast_le.mpr this).trans hW.card_le_evcDim
  have h1 := agnostic_vcDim_lower_bound_of_isRPACLearnerFor hbdd hε hδ hlearn
  have h2 := agnostic_log_lower_bound_of_isRPACLearnerFor hevc hε hlearn
  calc ((vcDim C : ℝ) + 8 * Real.log (1 / (4 * (δ : ℝ)))) / (1408 * (ε : ℝ) ^ 2)
      = ((vcDim C : ℝ) / (704 * (ε : ℝ) ^ 2) +
          Real.log (1 / (4 * (δ : ℝ))) / (88 * (ε : ℝ) ^ 2)) / 2 := by ring
    _ ≤ ((m : ℝ) + m) / 2 := by linarith
    _ = m := by ring

/-- **Uniform-convergence `Ω((d + log (1 / δ)) / ε²)` lower bound**
([ShalevShwartzBenDavid2014, Theorem 6.8, item 1]): for any class of finite VC dimension
`d ≥ 1`, every sample size `m` guaranteeing `ε`-representativeness with failure probability at
most `δ` over all probability distributions (`ε ≤ 1 / 16`, `δ < 1 / 6`) satisfies
`(d + 8 log (1 / (4 δ))) / (5632 ε²) ≤ m`. Derived from `agnostic_lower_bound_of_isRPACLearnerFor`
via `exists_isERM` and `IsRepresentative.error_le_optimalError_add`. -/
theorem uniformConvergence_lower_bound {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {C : ConceptClass α Bool} (hbdd : HasFiniteVCDim C)
    (hvc : 1 ≤ vcDim C) {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 16)
    (hδ : (δ : ℝ) < 1 / 6)
    (huc : ∀ (D : Measure (α × Bool)) [IsProbabilityMeasure D],
      Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C (ε : ℝ) S} ≤ (δ : ℝ≥0∞)) :
    ((vcDim C : ℝ) + 8 * Real.log (1 / (4 * (δ : ℝ)))) / (5632 * (ε : ℝ) ^ 2) ≤ m := by
  obtain ⟨W, -, hW⟩ := exists_shattered_card_eq_vcDim hbdd hvc
  obtain ⟨c, hc, -⟩ := hW ∅ (Set.empty_subset _)
  obtain ⟨A, hA⟩ := exists_isERM (m := m) ⟨c, hc⟩
  let ε₂ : Set.Ioo (0 : ℝ≥0) 1 := ⟨2 * ε.val, mul_pos two_pos ε.property.1, by
    have : (ε : ℝ) ≤ 1 / 16 := hε
    exact_mod_cast (by linarith : 2 * (ε : ℝ) < 1)⟩
  have hε₂ : (ε₂ : ℝ) ≤ 1 / 8 := by change 2 * (ε : ℝ) ≤ 1 / 8; linarith
  have hlearn : IsPACLearnerFor m ε₂ δ C Set.univ := by
    refine ⟨A, fun D _ _ => ?_⟩
    refine (measure_mono (t := {S | ¬ IsRepresentative D C (ε : ℝ) S}) fun S hS hrep => ?_).trans
      (huc D)
    have hrep' : IsRepresentative D C ((ε₂ : ℝ) / 2) S := by
      rwa [show (ε₂ : ℝ) / 2 = ε.val by change (2 * (ε : ℝ)) / 2 = ε; ring]
    have hle := hrep'.error_le_optimalError_add hA
    rw [ENNReal.ofReal_coe_nnreal] at hle
    exact (not_le.mpr hS) hle
  have hlb := agnostic_lower_bound_of_isRPACLearnerFor hbdd hvc hε₂ hδ
    (hlearn.toIsRPACLearnerFor : IsRPACLearnerFor.{_, _, 0} m ε₂ δ C Set.univ)
  refine hlb.trans_eq' ?_
  change ((vcDim C : ℝ) + 8 * Real.log (1 / (4 * (δ : ℝ)))) /
      (1408 * (2 * (ε : ℝ)) ^ 2) = _
  ring

end AgnosticLower

/-! ### Two-sided quantitative Fundamental Theorem (Theorem 6.8) -/

section ComplexityComparison

/-- Deterministic learners are randomized learners, so randomized sample complexity never exceeds
deterministic sample complexity. -/
private theorem rsampleComplexity_le_sampleComplexity {α : Type*} [MeasurableSpace α]
    {C : ConceptClass α Bool} {ε δ : Set.Ioo (0 : ℝ≥0) 1} {𝒟 : Set (Measure (α × Bool))}
    (h : ∃ m, IsPACLearnerFor m ε δ C 𝒟) :
    rsampleComplexity C ε δ 𝒟 ≤ sampleComplexity IsPACLearnerFor C ε δ 𝒟 :=
  sampleComplexity_le_of_forall (fun hm => hm.toIsRPACLearnerFor) h

end ComplexityComparison

section QuantitativeFundamentalTheorem

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

/-- **Quantitative Fundamental Theorem — Uniform Convergence (Item 1)**
([ShalevShwartzBenDavid2014, Theorem 6.8, item 1]): on a countable domain with measurable
singletons, for any binary class `C` of finite VC dimension `d ≥ 1`, `ε ≤ 1 / 16`, and `δ < 1 / 6`,
the minimum sample size `m` guaranteeing `ε`-representativeness over all distributions with
probability at least `1 - δ` lies between `(d + 8 log (1 / (4 δ))) / (5632 ε²)` and
`⌈chainingSampleSize d ε δ⌉₊`. -/
theorem fundamental_theorem_quantitative_uniformConvergence {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) (hvc : 1 ≤ vcDim C) {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hε : (ε : ℝ) ≤ 1 / 16) (hδ : (δ : ℝ) < 1 / 6) :
    ((vcDim C : ℝ) + 8 * Real.log (1 / (4 * (δ : ℝ)))) / (5632 * (ε : ℝ) ^ 2) ≤
        ((sInf ({m : ℕ | ∀ (D : Measure (α × Bool)) [IsProbabilityMeasure D],
          Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C (ε : ℝ) S} ≤
            (δ : ℝ≥0∞)} : Set ℕ) : ℕ) : ℝ) ∧
      sInf ({m : ℕ | ∀ (D : Measure (α × Bool)) [IsProbabilityMeasure D],
          Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C (ε : ℝ) S} ≤
            (δ : ℝ≥0∞)} : Set ℕ) ≤
        ⌈chainingSampleSize (vcDim C) ε.val δ.val⌉₊ := by
  have hub : ⌈chainingSampleSize (vcDim C) ε.val δ.val⌉₊ ∈
      ({m : ℕ | ∀ (D : Measure (α × Bool)) [IsProbabilityMeasure D],
        Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C (ε : ℝ) S} ≤
          (δ : ℝ≥0∞)} : Set ℕ) := fun D _ => by
    have h := measure_pi_not_isRepresentative_le_of_chainingSampleSize_le D
      (fun _ hW => hW.card_le_vcDim hbdd) (by exact_mod_cast ε.property.1)
      (by exact_mod_cast δ.property.1) (Nat.le_ceil _)
    exact h.trans (le_of_eq (ENNReal.ofReal_coe_nnreal (p := δ.val)))
  exact ⟨uniformConvergence_lower_bound hbdd hvc hε hδ (Nat.sInf_mem ⟨_, hub⟩), Nat.sInf_le hub⟩

/-- **Quantitative Fundamental Theorem — Realizable Setting**
([ShalevShwartzBenDavid2014, Theorem 6.8]): on a countable domain with measurable singletons,
for any binary class `C` of finite VC dimension `d ≥ 2`, and `ε ≤ 1 / 8`, `δ < 1 / 14`, both the
randomized and deterministic realizable sample complexities lie between
`(d + 16 log (1 / (2 δ))) / (128 ε)` and `min ⌈vcSampleSize d ε δ⌉₊ ⌈d / (ε δ)⌉₊`. -/
theorem fundamental_theorem_quantitative_realizable {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) (hvc : 2 ≤ vcDim C) {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14) :
    ((vcDim C : ℝ) + 16 * Real.log (1 / (2 * (δ : ℝ)))) / (128 * (ε : ℝ)) ≤
        (rsampleComplexity C ε δ (realizableDistributions C) : ℝ) ∧
      rsampleComplexity C ε δ (realizableDistributions C) ≤
        sampleComplexity IsPACLearnerFor C ε δ (realizableDistributions C) ∧
      sampleComplexity IsPACLearnerFor C ε δ (realizableDistributions C) ≤
        min ⌈vcSampleSize (vcDim C) ε.val δ.val⌉₊ ⌈(vcDim C : ℝ≥0) / (ε.val * δ.val)⌉₊ := by
  have hpac : ∃ m, IsPACLearnerFor m ε δ C (realizableDistributions C) :=
    (isPACLearnable_realizableDistributions_of_hasFiniteVCDim hbdd) ε δ
  have hrpac : ∃ m, IsRPACLearnerFor.{_, _, 0} m ε δ C (realizableDistributions C) :=
    let ⟨m, hm⟩ := hpac
    ⟨m, hm.toIsRPACLearnerFor⟩
  refine ⟨?_, rsampleComplexity_le_sampleComplexity hpac, ?_⟩
  · exact realizable_lower_bound_of_isRPACLearnerFor hbdd hvc hε hδ subset_rfl
      (Nat.sInf_mem (s := {m | IsRPACLearnerFor.{_, _, 0} m ε δ C (realizableDistributions C)})
        hrpac)
  · exact le_min
      (sampleComplexity_realizableDistributions_le_of_hasFiniteVCDim hbdd ε δ)
      (sampleComplexity_realizableDistributions_le_div_vcDim hbdd ε δ)

/-- **Quantitative Fundamental Theorem — Agnostic Setting**
([ShalevShwartzBenDavid2014, Theorem 6.8]): on a countable domain with measurable singletons,
for any binary class `C` of finite VC dimension `d ≥ 1`, and `ε ≤ 1 / 8`, `δ < 1 / 6`, both the
randomized and deterministic agnostic sample complexities lie between
`(d + 8 log (1 / (4 δ))) / (1408 ε²)` and `⌈chainingSampleSize d (ε / 2) δ⌉₊`. -/
theorem fundamental_theorem_quantitative_agnostic {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) (hvc : 1 ≤ vcDim C) {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 6) :
    ((vcDim C : ℝ) + 8 * Real.log (1 / (4 * (δ : ℝ)))) / (1408 * (ε : ℝ) ^ 2) ≤
        (rsampleComplexity C ε δ Set.univ : ℝ) ∧
      rsampleComplexity C ε δ Set.univ ≤
        sampleComplexity IsPACLearnerFor C ε δ Set.univ ∧
      sampleComplexity IsPACLearnerFor C ε δ Set.univ ≤
        ⌈chainingSampleSize (vcDim C) ((ε.val : ℝ) / 2) δ.val⌉₊ := by
  have hpac : ∃ m, IsPACLearnerFor m ε δ C Set.univ :=
    ⟨_, isPACLearnerFor_univ_of_chainingSampleSize_le
      (fun _ hW => hW.card_le_vcDim hbdd) (Nat.le_ceil _)⟩
  have hrpac : ∃ m, IsRPACLearnerFor.{_, _, 0} m ε δ C Set.univ :=
    let ⟨m, hm⟩ := hpac
    ⟨m, hm.toIsRPACLearnerFor⟩
  exact ⟨agnostic_lower_bound_of_isRPACLearnerFor hbdd hvc hε hδ
      (Nat.sInf_mem (s := {m | IsRPACLearnerFor.{_, _, 0} m ε δ C Set.univ}) hrpac),
    rsampleComplexity_le_sampleComplexity hpac,
    sampleComplexity_univ_le_chainingSampleSize hbdd ε δ⟩

/-- **The Fundamental Theorem of Statistical Learning (Quantitative Version)**
([ShalevShwartzBenDavid2014, Theorem 6.8, Section 6.4, pp. 72–73]): on a countable domain with
measurable singletons, for a binary class `C` of finite VC dimension `d ≥ 2`, `ε ≤ 1 / 16`, and
`δ < 1 / 14`, packages all three items of Theorem 6.8:
1. uniform convergence sample complexity (`Θ((d + log (1 / δ)) / ε²)`);
2. deterministic and randomized agnostic PAC sample complexities (`Θ((d + log (1 / δ)) / ε²)`);
3. deterministic and randomized realizable PAC sample complexities (`Ω((d + log (1 / δ)) / ε)` to
   `min ⌈vcSampleSize d ε δ⌉₊ ⌈d / (ε δ)⌉₊`). -/
theorem fundamental_theorem_quantitative {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) (hvc : 2 ≤ vcDim C) {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hε : (ε : ℝ) ≤ 1 / 16) (hδ : (δ : ℝ) < 1 / 14) :
    (((vcDim C : ℝ) + 8 * Real.log (1 / (4 * (δ : ℝ)))) / (5632 * (ε : ℝ) ^ 2) ≤
        ((sInf ({m : ℕ | ∀ (D : Measure (α × Bool)) [IsProbabilityMeasure D],
          Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C (ε : ℝ) S} ≤
            (δ : ℝ≥0∞)} : Set ℕ) : ℕ) : ℝ) ∧
      sInf ({m : ℕ | ∀ (D : Measure (α × Bool)) [IsProbabilityMeasure D],
          Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C (ε : ℝ) S} ≤
            (δ : ℝ≥0∞)} : Set ℕ) ≤
        ⌈chainingSampleSize (vcDim C) ε.val δ.val⌉₊) ∧
    (((vcDim C : ℝ) + 8 * Real.log (1 / (4 * (δ : ℝ)))) / (1408 * (ε : ℝ) ^ 2) ≤
        (rsampleComplexity C ε δ Set.univ : ℝ) ∧
      rsampleComplexity C ε δ Set.univ ≤
        sampleComplexity IsPACLearnerFor C ε δ Set.univ ∧
      sampleComplexity IsPACLearnerFor C ε δ Set.univ ≤
        ⌈chainingSampleSize (vcDim C) ((ε.val : ℝ) / 2) δ.val⌉₊) ∧
    (((vcDim C : ℝ) + 16 * Real.log (1 / (2 * (δ : ℝ)))) / (128 * (ε : ℝ)) ≤
        (rsampleComplexity C ε δ (realizableDistributions C) : ℝ) ∧
      rsampleComplexity C ε δ (realizableDistributions C) ≤
        sampleComplexity IsPACLearnerFor C ε δ (realizableDistributions C) ∧
      sampleComplexity IsPACLearnerFor C ε δ (realizableDistributions C) ≤
        min ⌈vcSampleSize (vcDim C) ε.val δ.val⌉₊ ⌈(vcDim C : ℝ≥0) / (ε.val * δ.val)⌉₊) :=
  ⟨fundamental_theorem_quantitative_uniformConvergence hbdd (by omega) hε (hδ.trans (by norm_num)),
    fundamental_theorem_quantitative_agnostic hbdd (by omega) (hε.trans (by norm_num))
      (hδ.trans (by norm_num)),
    fundamental_theorem_quantitative_realizable hbdd hvc (hε.trans (by norm_num)) hδ⟩

end QuantitativeFundamentalTheorem

end Cslib.MachineLearning.PACLearning
