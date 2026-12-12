/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.AgnosticLogLowerBound
public import CslibFrontier.MachineLearning.PACLearning.RealizableLogLowerBound
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.MachineLearning.PACLearning.VCLowerBound
import CslibFrontier.Probability.Hellinger
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.Minimax.Assouad
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Agnostic VC-Dimension and Combined PAC Sample-Complexity Lower Bounds

This module formalizes the agnostic VC-dimension lower bound `Ω(d / ε²)` via Assouad's hypercube
lemma (`Cslib.Probability.PMF.assouad_avg_ge`) [Assouad1983] [Tsybakov2009, Section 2.7.2,
Theorem 2.12] and i.i.d. Hellinger subadditivity
(`Cslib.Probability.PMF.dist_iid_le_sqrt_two_mul_nat_mul_hellingerDist`), and combines it with the
confidence lower bound from `AgnosticLogLowerBound.lean` (while re-exporting both
`RealizableLogLowerBound.lean` and `AgnosticLogLowerBound.lean`).

## Main results

* `agnostic_vc_lower_bound_of_dom`, `agnostic_vc_lower_bound_randomized`,
  `agnostic_vc_lower_bound`: agnostic `Ω(d / ε²)` lower bound.
* `agnostic_combine_dim_log_bound`, `agnostic_sample_complexity_lower_bound_randomized`,
  `agnostic_sample_complexity_lower_bound`, `rsampleComplexity_univ_ge_of_vcDim`,
  `sampleComplexity_univ_ge_of_vcDim`: combined agnostic `Ω((d + log (1 / δ)) / ε²)` lower bound.

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Theorem 6.8.
* [A. B. Tsybakov, *Introduction to Nonparametric Estimation*][Tsybakov2009], Section 2.7.2,
  Theorem 2.12.
* [P. Assouad, *Densité et dimension*][Assouad1983]
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal unitInterval Cslib.Probability.PMF

namespace Cslib.MachineLearning.PACLearning

section AgnosticVC

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

private noncomputable def biasedLabelPMF {ι : Type*} [Fintype ι] [Nonempty ι]
    (pHi : I) (v : ι → Bool) : PMF (ι × Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype ι).bind fun x =>
    (Cslib.Probability.PMF.coin pHi).map fun b => (x, if b then v x else !v x)

private theorem biasedLabelPMF_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    (pHi : I) (v : ι → Bool) (x : ι) (y : Bool) :
    biasedLabelPMF pHi v (x, y) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ *
        if y = v x then ENNReal.ofReal (pHi : ℝ) else ENNReal.ofReal (1 - (pHi : ℝ)) := by
  classical
  rw [biasedLabelPMF, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x]
  · rw [Cslib.Probability.PMF.uniformOfFintype_apply, PMF.map_apply, tsum_fintype,
      Fintype.sum_bool]
    congr 1
    cases hy : y <;> cases hv : v x <;> simp [Cslib.Probability.PMF.coin_apply]
  · intro u _ hux
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    have hne : x ≠ u := fun h => hux h.symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ x) h

private theorem biasedLabelPMF_apply_toReal {ι : Type*} [Fintype ι] [Nonempty ι]
    (pHi : I) (v : ι → Bool) (x : ι) (y : Bool) :
    (biasedLabelPMF pHi v (x, y)).toReal =
      (Fintype.card ι : ℝ)⁻¹ * if y = v x then (pHi : ℝ) else 1 - (pHi : ℝ) := by
  rw [biasedLabelPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  split_ifs
  · exact ENNReal.toReal_ofReal pHi.property.1
  · exact ENNReal.toReal_ofReal (sub_nonneg.mpr pHi.property.2)

private theorem error_biasedLabelPMF_toReal {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (v h : ι → Bool) :
    let pHi : I := ⟨1 / 2 + η, by linarith, by linarith⟩
    (error (biasedLabelPMF pHi v).toMeasure h).toReal =
      (1 / 2 - η) + ∑ x : ι, if h x ≠ v x then 2 * η / (Fintype.card ι : ℝ) else 0 := by
  classical
  intro pHi
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [error, Cslib.Probability.PMF.pmf_toMeasure_apply_eq_toOuterMeasure,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  have hcoord : ∀ x : ι,
      (∑ y : Bool, if (x, y) ∈ {p : ι × Bool | h p.1 ≠ p.2} then
          (biasedLabelPMF pHi v (x, y)).toReal else 0) =
        (Fintype.card ι : ℝ)⁻¹ * (1 / 2 - η) +
          if h x ≠ v x then 2 * η / (Fintype.card ι : ℝ) else 0 := fun x => by
    rw [Fintype.sum_bool]
    simp only [Set.mem_ofPred_eq, biasedLabelPMF_apply_toReal, pHi]
    cases hx : h x <;> cases vx : v x <;>
      simp only [ne_eq, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
        not_true_eq_false, ↓reduceIte] <;> field_simp [hd_pos.ne'] <;> ring
  rw [Finset.sum_congr rfl fun x _ => by convert hcoord x, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  congr 1
  field_simp [hd_pos.ne']

private theorem hellingerSq_biasedLabelPMF_update_le {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (v : ι → Bool) (i : ι) :
    let pHi : I := ⟨1 / 2 + η, by linarith, by linarith⟩
    Cslib.Probability.PMF.hellingerSq (biasedLabelPMF pHi v)
      (biasedLabelPMF pHi (Function.update v i (!v i))) ≤
        4 * η ^ 2 / (Fintype.card ι : ℝ) := by
  intro pHi
  set v' := Function.update v i (!v i)
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcoord_eq : ∀ x : ι, x ≠ i →
      (∑ y : Bool, Real.sqrt ((biasedLabelPMF pHi v (x, y)).toReal *
          (biasedLabelPMF pHi v' (x, y)).toReal)) = (Fintype.card ι : ℝ)⁻¹ := fun x hxi => by
    have hvx : v' x = v x := Function.update_of_ne hxi _ v
    rw [Fintype.sum_bool]
    simp only [biasedLabelPMF_apply_toReal, hvx, pHi]
    cases vx : v x <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    · rw [Real.sqrt_mul_self (mul_nonneg (by positivity) (by linarith)),
        Real.sqrt_mul_self (mul_nonneg (by positivity) (by linarith))]
      ring
    · rw [Real.sqrt_mul_self (mul_nonneg (by positivity) (by linarith)),
        Real.sqrt_mul_self (mul_nonneg (by positivity) (by linarith))]
      ring
  have hcoord_i :
      (∑ y : Bool, Real.sqrt ((biasedLabelPMF pHi v (i, y)).toReal *
          (biasedLabelPMF pHi v' (i, y)).toReal)) =
        (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (1 - 4 * η ^ 2) := by
    have hvi : v' i = !v i := Function.update_self i _ v
    rw [Fintype.sum_bool]
    simp only [biasedLabelPMF_apply_toReal, hvi, pHi]
    have h1 : (Fintype.card ι : ℝ)⁻¹ * (1 / 2 + η) * ((Fintype.card ι : ℝ)⁻¹ *
        (1 - (1 / 2 + η))) =
        ((Fintype.card ι : ℝ)⁻¹ / 2) ^ 2 * (1 - 4 * η ^ 2) := by ring
    have h2 : (Fintype.card ι : ℝ)⁻¹ * (1 - (1 / 2 + η)) *
        ((Fintype.card ι : ℝ)⁻¹ * (1 / 2 + η)) =
        ((Fintype.card ι : ℝ)⁻¹ / 2) ^ 2 * (1 - 4 * η ^ 2) := by ring
    cases vi : v i <;> simp only [Bool.not_false, Bool.not_true, Bool.true_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    · rw [h1, h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    · rw [h1, h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
  have hbc : Cslib.Probability.PMF.bhattacharyya (biasedLabelPMF pHi v) (biasedLabelPMF pHi v') =
      1 - (1 - Real.sqrt (1 - 4 * η ^ 2)) / (Fintype.card ι : ℝ) := by
    rw [Cslib.Probability.PMF.bhattacharyya_eq_sum, Fintype.sum_prod_type,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hcoord_i,
      Finset.sum_congr rfl fun x hx => hcoord_eq x (Finset.ne_of_mem_erase hx),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    field_simp [hd_pos.ne']
    ring
  rw [Cslib.Probability.PMF.hellingerSq_eq_one_sub_bhattacharyya, hbc, sub_sub_cancel]
  exact div_le_div_of_nonneg_right
    (Real.one_sub_sqrt_one_sub_le (by positivity) (by nlinarith)) hd_pos.le

/-- Optimal risk over a shattered concept class on the biased-label distribution
`biasedLabelPMF ⟨1/2 + η, _⟩ v` equals `1/2 - η`. -/
private theorem optimalError_biasedLabelPMF [Fintype α] [Nonempty α]
    {C : ConceptClass α Bool} (hshat : SetShatters C Set.univ)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (v : α → Bool) :
    optimalError (biasedLabelPMF ⟨1 / 2 + η, by linarith, by linarith⟩ v).toMeasure C =
      ENNReal.ofReal (1 / 2 - η) := by
  classical
  have hvC : v ∈ C := by
    obtain ⟨c, hc, hcv⟩ := hshat {x : α | v x = true} (Set.subset_univ _)
    have heq : c = v := funext fun x => by
      have hx := congrArg (x ∈ ·) hcv
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
        and_true, Set.mem_ofPred_eq] at hx
      cases hcx : c x <;> cases hvx : v x <;> simp_all
    rwa [← heq]
  apply le_antisymm
  · calc optimalError _ C ≤ error _ v := iInf₂_le v hvC
      _ = ENNReal.ofReal (error _ v).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ = ENNReal.ofReal (1 / 2 - η) := by
          rw [error_biasedLabelPMF_toReal hη0 hη v v]
          simp
  · refine le_iInf₂ fun h _ => ?_
    have hne : error (biasedLabelPMF ⟨1 / 2 + η, by linarith, by linarith⟩ v).toMeasure h ≠ ⊤ :=
      measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne, error_biasedLabelPMF_toReal hη0 hη v h]
    exact ENNReal.ofReal_le_ofReal (by
      linarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) =>
        show 0 ≤ if h x ≠ v x then 2 * η / (Fintype.card α : ℝ) else 0 by split_ifs <;> positivity])

/-- Per-vertex Markov inequality converting excess Hamming loss under `biasedLabelPMF` into the
`ε`-excess-risk failure probability of a deterministic learner `L`. -/
private theorem biasedLabelPMF_markov [Fintype α] [Nonempty α]
    {C : ConceptClass α Bool} (hshat : SetShatters C Set.univ)
    {m : ℕ} {ε : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (L : Learner α Bool m)
    (v : α → Bool) :
    let η : ℝ := 2 * (ε : ℝ)
    let P : PMF (α × Bool) :=
      biasedLabelPMF ⟨1 / 2 + η, by linarith [NNReal.coe_pos.2 ε.property.1], by linarith⟩ v
    ∑ S : LabeledSample α Bool m, (Cslib.Probability.PMF.iid P m S).toReal *
        (∑ x : α, if L S x ≠ v x then 2 * η / (Fintype.card α : ℝ) else 0) ≤
      (ε : ℝ) + 2 * η * ((Measure.pi fun _ : Fin m => P.toMeasure)
        {S : LabeledSample α Bool m |
          optimalError P.toMeasure C + ↑ε.val < error P.toMeasure (L S)}).toReal := by
  classical
  intro η P
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  have hη0 : 0 < η := by positivity
  have hη_le : η ≤ 1 / 2 := by dsimp [η]; linarith
  have hd_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  set Ev : Set (LabeledSample α Bool m) :=
    {S | optimalError P.toMeasure C + ↑ε.val < error P.toMeasure (L S)}
  have hS_le (S : LabeledSample α Bool m) :
      (∑ x : α, if L S x ≠ v x then 2 * η / (Fintype.card α : ℝ) else 0) ≤
        (ε : ℝ) + 2 * η * if S ∈ Ev then (1 : ℝ) else 0 := by
    by_cases hS : S ∈ Ev
    · simp only [hS, ↓reduceIte, mul_one]
      have hloss_le : (∑ x : α, if L S x ≠ v x then 2 * η / (Fintype.card α : ℝ) else 0) ≤
          2 * η :=
        (Finset.sum_le_sum fun x _ => show (if L S x ≠ v x then 2 * η / (Fintype.card α : ℝ)
          else 0) ≤ 2 * η / (Fintype.card α : ℝ) by split_ifs <;> [exact le_rfl; positivity]).trans
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hd_pos.ne'])
      linarith
    · simp only [hS, ↓reduceIte, mul_zero, add_zero]
      have hnot : ¬ (optimalError P.toMeasure C + ↑ε.val < error P.toMeasure (L S)) := hS
      have hne : error P.toMeasure (L S) ≠ ⊤ := measure_ne_top _ _
      rw [not_lt, optimalError_biasedLabelPMF hshat hη0.le hη_le v, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ 1 / 2 - η) hε0.le,
        ← ENNReal.ofReal_toReal hne, error_biasedLabelPMF_toReal hη0.le hη_le v (L S)] at hnot
      linarith [(ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hnot]
  calc _ ≤ ∑ S : LabeledSample α Bool m, (Cslib.Probability.PMF.iid P m S).toReal *
          ((ε : ℝ) + 2 * η * if S ∈ Ev then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hS_le S) ENNReal.toReal_nonneg
    _ = (ε : ℝ) * (∑ S, (Cslib.Probability.PMF.iid P m S).toReal) +
          2 * η * (∑ S, (Cslib.Probability.PMF.iid P m S).toReal *
            if S ∈ Ev then (1 : ℝ) else 0) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [Cslib.Probability.PMF.sum_toReal, mul_one,
          ← Cslib.Probability.PMF.pmf_toMeasure_toReal_eq_sum_ite,
          ← Cslib.Probability.PMF.measure_pi_toMeasure_eq_iid_toMeasure]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem biasedLabelPMF_edge_dist_le [Fintype α] [DecidableEq α] [Nonempty α]
    {m : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / 2) (i : α) (v : α → Bool) :
    let P : (α → Bool) → PMF (α × Bool) :=
      biasedLabelPMF ⟨1 / 2 + η, by linarith, by linarith⟩
    dist (Cslib.Probability.PMF.iid (P v) m)
        (Cslib.Probability.PMF.iid (P (Function.update v i (!v i))) m) ≤
      Real.sqrt (8 * m * η ^ 2 / (Fintype.card α : ℝ)) := by
  intro P
  have h1 := Cslib.Probability.PMF.dist_iid_le_sqrt_two_mul_nat_mul_hellingerDist
    (P v) (P (Function.update v i (!v i))) m
  rw [Cslib.Probability.PMF.hellingerDist_eq_sqrt_hellingerSq,
    ← Real.sqrt_mul (by positivity)] at h1
  refine h1.trans (Real.sqrt_le_sqrt ?_)
  have h2 := hellingerSq_biasedLabelPMF_update_le hη0 hη_le v i
  calc 2 * (m : ℝ) * Cslib.Probability.PMF.hellingerSq (P v) (P (Function.update v i (!v i)))
      ≤ 2 * (m : ℝ) * (4 * η ^ 2 / (Fintype.card α : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 8 * (m : ℝ) * η ^ 2 / (Fintype.card α : ℝ) := by ring

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem biasedLabelPMF_assouad_lhs [Fintype α] [DecidableEq α] [Nonempty α]
    {m : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / 2) :
    let P : (α → Bool) → PMF (α × Bool) :=
      biasedLabelPMF ⟨1 / 2 + η, by linarith, by linarith⟩
    let τ : ℝ := Real.sqrt (8 * m * η ^ 2 / (Fintype.card α : ℝ))
    η * (1 - τ) ≤ (2 * η / (Fintype.card α : ℝ) / 2) * ∑ i : α,
      (1 - (Fintype.card (α → Bool) : ℝ)⁻¹ * ∑ v : α → Bool,
        dist (Cslib.Probability.PMF.iid (P v) m)
          (Cslib.Probability.PMF.iid (P (Function.update v i (!v i))) m)) := by
  intro P τ
  have hd_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hcube_pos : (0 : ℝ) < Fintype.card (α → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm (i : α) : 1 - τ ≤ 1 - (Fintype.card (α → Bool) : ℝ)⁻¹ * ∑ v : α → Bool,
      dist (Cslib.Probability.PMF.iid (P v) m)
        (Cslib.Probability.PMF.iid (P (Function.update v i (!v i))) m) := by
    have hsum_le : ∑ v : α → Bool, dist (Cslib.Probability.PMF.iid (P v) m)
        (Cslib.Probability.PMF.iid (P (Function.update v i (!v i))) m) ≤
        (Fintype.card (α → Bool) : ℝ) * τ := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
          biasedLabelPMF_edge_dist_le hη0 hη_le (m := m) i v
    have havg := (inv_mul_le_iff₀ hcube_pos).mpr hsum_le
    linarith
  calc η * (1 - τ) = (2 * η / (Fintype.card α : ℝ) / 2) * ∑ _i : α, (1 - τ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hd_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by positivity)

/-- Pointwise Assouad + Markov bound for a deterministic learner `L` on the hypercube of
biased-label distributions `biasedLabelPMF ⟨1/2 + 2ε, _⟩ v`. -/
private theorem biasedLabelPMF_assouad_markov [Fintype α] [DecidableEq α] [Nonempty α]
    {C : ConceptClass α Bool} (hshat : SetShatters C Set.univ)
    {m : ℕ} {ε : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (L : Learner α Bool m) :
    let η : ℝ := 2 * (ε : ℝ)
    let P : (α → Bool) → PMF (α × Bool) :=
      biasedLabelPMF ⟨1 / 2 + η, by linarith [NNReal.coe_pos.2 ε.property.1], by linarith⟩
    η * (1 - Real.sqrt (8 * m * η ^ 2 / (Fintype.card α : ℝ))) ≤ (ε : ℝ) +
      2 * η * ((Fintype.card (α → Bool) : ℝ)⁻¹ * ∑ v : α → Bool,
        ((Measure.pi fun _ : Fin m => (P v).toMeasure)
          {S : LabeledSample α Bool m |
            optimalError (P v).toMeasure C + ↑ε.val < error (P v).toMeasure (L S)}).toReal) := by
  intro η P
  have hη0 : 0 < η := mul_pos two_pos (NNReal.coe_pos.2 ε.property.1)
  have hη_le : η ≤ 1 / 2 := by linarith
  have hcube_pos : (0 : ℝ) < Fintype.card (α → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  let coordLoss (x : α) (h v : α → Bool) : ℝ :=
    if h x ≠ v x then 2 * η / (Fintype.card α : ℝ) else 0
  let loss (h v : α → Bool) : ℝ := ∑ x : α, coordLoss x h v
  have hass := Cslib.Probability.PMF.assouad_avg_ge
    (fun v => Cslib.Probability.PMF.iid (P v) m)
    (coordLoss := coordLoss) (loss := loss) (sep := 2 * η / (Fintype.card α : ℝ))
    (fun _ _ _ => by dsimp [coordLoss]; split_ifs <;> positivity) (fun _ _ => le_rfl)
    (fun x h v => by
      dsimp [coordLoss]; rw [Function.update_self]; cases h x <;> cases v x <;> simp) L
  have havg_markov : (Fintype.card (α → Bool) : ℝ)⁻¹ * ∑ v : α → Bool,
      ∑ S : LabeledSample α Bool m, (Cslib.Probability.PMF.iid (P v) m S).toReal * loss (L S) v ≤
      (ε : ℝ) + 2 * η * ((Fintype.card (α → Bool) : ℝ)⁻¹ * ∑ v : α → Bool,
        ((Measure.pi fun _ : Fin m => (P v).toMeasure)
          {S : LabeledSample α Bool m |
            optimalError (P v).toMeasure C + ↑ε.val < error (P v).toMeasure (L S)}).toReal) := by
    calc _ ≤ (Fintype.card (α → Bool) : ℝ)⁻¹ * ∑ v : α → Bool, ((ε : ℝ) + 2 * η *
            ((Measure.pi fun _ : Fin m => (P v).toMeasure)
              {S : LabeledSample α Bool m |
                optimalError (P v).toMeasure C + ↑ε.val < error (P v).toMeasure (L S)}).toReal) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun v _ => biasedLabelPMF_markov hshat hε L v)
            (inv_nonneg.mpr hcube_pos.le)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, mul_add, inv_mul_cancel_left₀ hcube_pos.ne']
          ring
  exact (biasedLabelPMF_assouad_lhs hη0.le hη_le).trans (hass.trans havg_markov)

/-- Finite-domain agnostic VC-dimension lower bound under an `AEMeasurable` dominating family `G`
of failure probabilities. -/
theorem agnostic_vc_lower_bound_of_dom [Fintype α] {C : ConceptClass α Bool}
    (hshat : SetShatters C Set.univ)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 4)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (A : Ω → Learner α Bool m) (G : Measure (α × Bool) → Ω → ℝ≥0∞)
    (hG : ∀ (D : Measure (α × Bool)) [IsProbabilityMeasure D],
      AEMeasurable (G D) Q ∧ (∫⁻ ω, G D ω ∂Q ≤ ↑δ.val) ∧
      ∀ ω, (Measure.pi fun _ : Fin m => D)
        {S : LabeledSample α Bool m | optimalError D C + ↑ε.val < error D (A ω S)} ≤ G D ω) :
    (1 - 4 * (δ : ℝ)) ^ 2 * (Fintype.card α : ℝ) / (128 * (ε : ℝ) ^ 2) ≤ m := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [Fintype.card_eq_zero]
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  have hδ0 : (0 : ℝ) < δ := NNReal.coe_pos.2 δ.property.1
  have hd_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hcube_pos : (0 : ℝ) < Fintype.card (α → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  let η : ℝ := 2 * (ε : ℝ)
  have hη0 : 0 < η := by positivity
  let P : (α → Bool) → PMF (α × Bool) :=
    biasedLabelPMF ⟨1 / 2 + η, by linarith, by linarith⟩
  set τ : ℝ := Real.sqrt (8 * m * η ^ 2 / (Fintype.card α : ℝ))
  have hmain : (Fintype.card (α → Bool) : ℝ) * ((η * (1 - τ) - (ε : ℝ)) / (2 * η)) ≤
      (Fintype.card (α → Bool) : ℝ) * (δ : ℝ) := by
    refine finset_lintegral_le Q hδ0.le (fun v => (hG (P v).toMeasure).1)
      (fun v => by simpa [ENNReal.ofReal_coe_nnreal] using (hG (P v).toMeasure).2.1) fun ω => ?_
    have h1 := biasedLabelPMF_assouad_markov hshat hε (A ω)
    have hdiv : (η * (1 - τ) - (ε : ℝ)) / (2 * η) ≤
        (Fintype.card (α → Bool) : ℝ)⁻¹ * ∑ v : α → Bool,
          ((Measure.pi fun _ : Fin m => (P v).toMeasure)
            {S : LabeledSample α Bool m |
              optimalError (P v).toMeasure C + ↑ε.val < error (P v).toMeasure (A ω S)}).toReal := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hsum_le : (Fintype.card (α → Bool) : ℝ) * ((η * (1 - τ) - (ε : ℝ)) / (2 * η)) ≤
        ∑ v : α → Bool, ((Measure.pi fun _ : Fin m => (P v).toMeasure)
          {S : LabeledSample α Bool m |
            optimalError (P v).toMeasure C + ↑ε.val < error (P v).toMeasure (A ω S)}).toReal := by
      rwa [← le_inv_mul_iff₀ hcube_pos]
    calc ENNReal.ofReal ((Fintype.card (α → Bool) : ℝ) * ((η * (1 - τ) - (ε : ℝ)) / (2 * η)))
        ≤ ENNReal.ofReal (∑ v : α → Bool, ((Measure.pi fun _ : Fin m => (P v).toMeasure)
            {S : LabeledSample α Bool m |
              optimalError (P v).toMeasure C + ↑ε.val < error (P v).toMeasure (A ω S)}).toReal) :=
          ENNReal.ofReal_le_ofReal hsum_le
      _ = ∑ v : α → Bool, (Measure.pi fun _ : Fin m => (P v).toMeasure)
            {S : LabeledSample α Bool m |
              optimalError (P v).toMeasure C + ↑ε.val < error (P v).toMeasure (A ω S)} := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
          exact Finset.sum_congr rfl fun _ _ => ENNReal.ofReal_toReal (measure_ne_top _ _)
      _ ≤ ∑ v : α → Bool, G (P v).toMeasure ω :=
          Finset.sum_le_sum fun v _ => (hG (P v).toMeasure).2.2 ω
  have hfinal : η * (1 - τ) ≤ (ε : ℝ) + 2 * η * (δ : ℝ) := by
    have hdiv := le_of_mul_le_mul_left hmain hcube_pos
    rw [div_le_iff₀ (by positivity)] at hdiv
    linarith
  have h14 : 1 - 4 * (δ : ℝ) ≤ 2 * τ := by
    dsimp [η] at hfinal
    nlinarith
  have hsq : (1 - 4 * (δ : ℝ)) ^ 2 ≤ 32 * (m : ℝ) * η ^ 2 / (Fintype.card α : ℝ) := by
    have hle : (1 - 4 * (δ : ℝ)) ^ 2 ≤ (2 * τ) ^ 2 := pow_le_pow_left₀ (by linarith) h14 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hle
    exact hle.trans_eq (by ring)
  rw [div_le_iff₀ (by positivity)]
  rw [le_div_iff₀ hd_pos] at hsq
  dsimp [η] at hsq
  linarith

/-- **Agnostic VC-dimension lower bound `Ω(d / ε²)`** [ShalevShwartzBenDavid2014, Theorem 6.8]
[Assouad1983] [Tsybakov2009, Section 2.7.2, Theorem 2.12]: if `C` shatters a finite set `W`, then
every randomized agnostic `(ε, δ)`-PAC learner (`ε ≤ 1 / 4`, `δ ≤ 1 / 4`) satisfies
`(1 - 4 δ)² |W| / (128 ε²) ≤ m`. -/
theorem agnostic_vc_lower_bound_randomized.{u} {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 4)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    (1 - 4 * (δ : ℝ)) ^ 2 * (W.card : ℝ) / (128 * (ε : ℝ) ^ 2) ≤ m := by
  set s : Set α := ↑W
  have hs_fin : s.Finite := W.finite_toSet
  let _ : Fintype s := hs_fin.fintype
  have hcard : Fintype.card s = W.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hlearn' : IsRPACLearnerFor.{_, _, u} m ε δ (restrictDomain C s) Set.univ :=
    hlearn.restrictDomain fun _ _ => Set.mem_univ _
  obtain ⟨Ω, _, Q, _, A, hA⟩ := hlearn'
  rw [← hcard]
  exact agnostic_vc_lower_bound_of_dom hW.restrictDomain hε hδ Q A _ fun D _ =>
    ⟨(hA D (Set.mem_univ _)).1, (hA D (Set.mem_univ _)).2, fun _ => le_rfl⟩

/-- Deterministic corollary of `agnostic_vc_lower_bound_randomized`. -/
theorem agnostic_vc_lower_bound {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 4)
    (hlearn : IsPACLearnerFor m ε δ C Set.univ) :
    (1 - 4 * (δ : ℝ)) ^ 2 * (W.card : ℝ) / (128 * (ε : ℝ) ^ 2) ≤ m :=
  agnostic_vc_lower_bound_randomized.{_, 0} hW hε hδ hlearn.toIsRPACLearnerFor

/-- Arithmetic combination of an agnostic `Ω(d / ε²)` dimension lower bound and an agnostic
`Ω(log (1 / δ) / ε²)` confidence lower bound into `((d : ℝ) + 64 log (1 / (4 δ))) / (1024 ε²) ≤ m`
for `δ ≤ 1 / 8`. -/
theorem agnostic_combine_dim_log_bound {d m : ℕ} {ε δ : ℝ} (hε0 : 0 < ε) (hδ : δ ≤ 1 / 8)
    (hdim : (1 - 4 * δ) ^ 2 * (d : ℝ) / (128 * ε ^ 2) ≤ m)
    (hlog : Real.log (1 / (4 * δ)) / (8 * ε ^ 2) ≤ m) :
    ((d : ℝ) + 64 * Real.log (1 / (4 * δ))) / (1024 * ε ^ 2) ≤ m := by
  have h14 : (1 / 4 : ℝ) ≤ (1 - 4 * δ) ^ 2 := by nlinarith
  have hdim' : (d : ℝ) ≤ 512 * ε ^ 2 * m := by
    rw [div_le_iff₀ (by positivity)] at hdim
    have hmul : (1 / 4 : ℝ) * (d : ℝ) ≤ (1 - 4 * δ) ^ 2 * (d : ℝ) :=
      mul_le_mul_of_nonneg_right h14 (Nat.cast_nonneg _)
    linarith
  rw [div_le_iff₀ (by positivity)] at hlog ⊢
  linarith

/-- **Combined agnostic PAC lower bound `Ω((d + log (1 / δ)) / ε²)`**
[ShalevShwartzBenDavid2014, Theorem 6.8]: if `C` shatters a nonempty finite set `W`, then every
randomized agnostic `(ε, δ)`-PAC learner (`ε ≤ 1 / 4`, `δ ≤ 1 / 8`) satisfies
`(|W| + 64 log (1 / (4 δ))) / (1024 ε²) ≤ m`. -/
theorem agnostic_sample_complexity_lower_bound_randomized.{u} {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W) (hWne : W.Nonempty)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 8)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    ((W.card : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤ m :=
  agnostic_combine_dim_log_bound (NNReal.coe_pos.2 ε.property.1) hδ
    (agnostic_vc_lower_bound_randomized hW hε (by linarith) hlearn)
    (agnostic_log_lower_bound_of_setShatters_randomized hW hWne hε hlearn)

/-- Deterministic corollary of `agnostic_sample_complexity_lower_bound_randomized`. -/
theorem agnostic_sample_complexity_lower_bound {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W) (hWne : W.Nonempty)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 8)
    (hlearn : IsPACLearnerFor m ε δ C Set.univ) :
    ((W.card : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤ m :=
  agnostic_sample_complexity_lower_bound_randomized.{_, 0} hW hWne hε hδ hlearn.toIsRPACLearnerFor

/-- **Combined agnostic randomized sample-complexity lower bound in terms of `vcDim`**
[ShalevShwartzBenDavid2014, Theorem 6.8]. -/
theorem rsampleComplexity_univ_ge_of_vcDim {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) (hvc : 1 ≤ vcDim C)
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 8)
    (hlearnable : {n : ℕ | IsRPACLearnerFor.{_, _, 0} n ε δ C Set.univ}.Nonempty) :
    ((vcDim C : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤
      rsampleComplexity C ε δ Set.univ := by
  obtain ⟨W, hWcard, hW⟩ := exists_setShatters_card_eq_vcDim hbdd le_rfl hvc
  rw [← hWcard] at hvc ⊢
  exact agnostic_sample_complexity_lower_bound_randomized hW (Finset.card_pos.mp hvc) hε hδ
    (Nat.sInf_mem hlearnable)

/-- **Combined agnostic deterministic sample-complexity lower bound in terms of `vcDim`**
[ShalevShwartzBenDavid2014, Theorem 6.8]. -/
theorem sampleComplexity_univ_ge_of_vcDim {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) (hvc : 1 ≤ vcDim C)
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 8)
    (hlearnable : {n : ℕ | IsPACLearnerFor n ε δ C Set.univ}.Nonempty) :
    ((vcDim C : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤
      sampleComplexity IsPACLearnerFor C ε δ Set.univ := by
  obtain ⟨W, hWcard, hW⟩ := exists_setShatters_card_eq_vcDim hbdd le_rfl hvc
  rw [← hWcard] at hvc ⊢
  exact agnostic_sample_complexity_lower_bound hW (Finset.card_pos.mp hvc) hε hδ
    (Nat.sInf_mem hlearnable)

end AgnosticVC

section RealizableEndpoints

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Realizable confidence lower bound `Ω(log (1 / δ) / ε)`**
[ShalevShwartzBenDavid2014, Theorem 6.8]: if `C` contains two concepts `c₀, c₁` that agree on
some point `x₁` and disagree on another point `x₀`, then every randomized `(ε, δ)`-PAC learner
(`ε ≤ 1 / 4`) over a family containing the realizable distributions uses at least
`log (1 / (2 δ)) / (4 ε)` examples. -/
theorem realizable_log_lower_bound_randomized.{u} {C : ConceptClass α Bool}
    {x₀ x₁ : α} {c₀ c₁ : α → Bool} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C)
    (heq : c₀ x₁ = c₁ x₁) (hdiff : c₀ x₀ ≠ c₁ x₀)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C 𝒟) :
    Real.log (1 / (2 * (δ : ℝ))) / (4 * (ε : ℝ)) ≤ m :=
  realizable_log_lower_bound_of_points_randomized hc₀ hc₁ heq hdiff hε h𝒟 hlearn

/-- Deterministic corollary of `realizable_log_lower_bound_randomized`. -/
theorem realizable_log_lower_bound {C : ConceptClass α Bool}
    {x₀ x₁ : α} {c₀ c₁ : α → Bool} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C)
    (heq : c₀ x₁ = c₁ x₁) (hdiff : c₀ x₀ ≠ c₁ x₀)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsPACLearnerFor m ε δ C 𝒟) :
    Real.log (1 / (2 * (δ : ℝ))) / (4 * (ε : ℝ)) ≤ m :=
  realizable_log_lower_bound_randomized.{_, 0} hc₀ hc₁ heq hdiff hε h𝒟
    hlearn.toIsRPACLearnerFor

/-- **Combined realizable PAC lower bound `Ω((d + log (1 / δ)) / ε)`**
[ShalevShwartzBenDavid2014, Theorem 6.8] [EHKV1989, §3, Theorem 1]: if `C` shatters a finite set
`W` of size `|W| ≥ 2`, then every randomized `(ε, δ)`-PAC learner (`ε ≤ 1 / 8`, `δ < 1 / 14`) over
a family containing the realizable distributions satisfies
`((|W| - 1) + 8 log (1 / (2 δ))) / (64 ε) ≤ m`. -/
theorem realizable_sample_complexity_lower_bound_randomized.{u} {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W) (hW2 : 2 ≤ W.card)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C 𝒟) :
    (((W.card : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤ m := by
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  have hvc := card_le_of_isRPACLearnerFor hW hε hδ h𝒟 hlearn
  have hlog := realizable_log_lower_bound_of_setShatters_randomized hW hW2 (by linarith) h𝒟 hlearn
  rw [div_le_iff₀ (by positivity)] at hlog ⊢
  linarith

/-- Deterministic corollary of `realizable_sample_complexity_lower_bound_randomized`. -/
theorem realizable_sample_complexity_lower_bound {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W) (hW2 : 2 ≤ W.card)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsPACLearnerFor m ε δ C 𝒟) :
    (((W.card : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤ m :=
  realizable_sample_complexity_lower_bound_randomized.{_, 0} hW hW2 hε hδ h𝒟
    hlearn.toIsRPACLearnerFor

/-- **Combined realizable randomized sample-complexity lower bound in terms of `vcDim`**
[ShalevShwartzBenDavid2014, Theorem 6.8]. -/
theorem rsampleComplexity_realizable_ge_of_vcDim {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) (hvc : 2 ≤ vcDim C)
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearnable : {n : ℕ | IsRPACLearnerFor.{_, _, 0} n ε δ C 𝒟}.Nonempty) :
    (((vcDim C : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤
      rsampleComplexity C ε δ 𝒟 := by
  obtain ⟨W, hWcard, hW⟩ := exists_setShatters_card_eq_vcDim hbdd (by omega) hvc
  rw [← hWcard] at hvc ⊢
  exact realizable_sample_complexity_lower_bound_randomized hW hvc hε hδ h𝒟
    (Nat.sInf_mem hlearnable)

/-- **Combined realizable deterministic sample-complexity lower bound in terms of `vcDim`**
[ShalevShwartzBenDavid2014, Theorem 6.8]. -/
theorem sampleComplexity_realizable_ge_of_vcDim {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) (hvc : 2 ≤ vcDim C)
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearnable : {n : ℕ | IsPACLearnerFor n ε δ C 𝒟}.Nonempty) :
    (((vcDim C : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤
      sampleComplexity IsPACLearnerFor C ε δ 𝒟 := by
  obtain ⟨W, hWcard, hW⟩ := exists_setShatters_card_eq_vcDim hbdd (by omega) hvc
  rw [← hWcard] at hvc ⊢
  exact realizable_sample_complexity_lower_bound hW hvc hε hδ h𝒟 (Nat.sInf_mem hlearnable)

end RealizableEndpoints

section AgnosticLogEndpoints

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Agnostic confidence lower bound `Ω(log (1 / δ) / ε²)`**
[ShalevShwartzBenDavid2014, Theorem 6.8] [LeCam1973]: if `C` contains two concepts differing on
some point `x₀`, then every randomized agnostic `(ε, δ)`-PAC learner (`ε ≤ 1 / 4`) uses at least
`log (1 / (4 δ)) / (8 ε²)` examples. -/
theorem agnostic_log_lower_bound_randomized.{u} {C : ConceptClass α Bool}
    {x₀ : α} {c₀ c₁ : α → Bool} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C) (hdiff : c₀ x₀ ≠ c₁ x₀)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    Real.log (1 / (4 * (δ : ℝ))) / (8 * (ε : ℝ) ^ 2) ≤ m :=
  agnostic_log_lower_bound_of_point_randomized hc₀ hc₁ hdiff hε hlearn

/-- Deterministic corollary of `agnostic_log_lower_bound_randomized`. -/
theorem agnostic_log_lower_bound {C : ConceptClass α Bool}
    {x₀ : α} {c₀ c₁ : α → Bool} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C) (hdiff : c₀ x₀ ≠ c₁ x₀)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    (hlearn : IsPACLearnerFor m ε δ C Set.univ) :
    Real.log (1 / (4 * (δ : ℝ))) / (8 * (ε : ℝ) ^ 2) ≤ m :=
  agnostic_log_lower_bound_randomized.{_, 0} hc₀ hc₁ hdiff hε hlearn.toIsRPACLearnerFor

end AgnosticLogEndpoints

end Cslib.MachineLearning.PACLearning
