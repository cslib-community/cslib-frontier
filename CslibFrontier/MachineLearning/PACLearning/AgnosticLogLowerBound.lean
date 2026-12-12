/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.DescFactorialExp
import CslibFrontier.MachineLearning.PACLearning.RealizableLogLowerBound
import CslibFrontier.MachineLearning.PACLearning.VCLowerBound
import CslibFrontier.Probability.Hellinger
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.Minimax.LeCam
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Agnostic `Ω(log (1 / δ) / ε²)` Confidence Lower Bound via Bhattacharyya–Le Cam

Whenever a binary concept class `C` contains two concepts differing at a single point `x₀`,
two-point Le Cam testing [LeCam1973] coupled with Bhattacharyya tensorization on `m` i.i.d.
biased-coin labels (`Cslib.Probability.PMF.bhattacharyya_iid`) yields
`log (1 / (4 δ)) / (8 ε²) ≤ m` for every randomized agnostic `(ε, δ)`-PAC learner with `ε ≤ 1 / 4`
and any learner operating over a finite dominating family (`agnostic_log_lower_bound_of_dom`).

## Main results

* `agnostic_log_lower_bound_of_dom`: finite-domain confidence lower bound under an `AEMeasurable`
  dominating failure-probability family.
* `agnostic_log_lower_bound_of_point_randomized`,
  `agnostic_log_lower_bound_of_setShatters_randomized`: agnostic `Ω(log (1 / δ) / ε²)` sample
  complexity lower bounds [ShalevShwartzBenDavid2014, Theorem 6.8] [LeCam1973].

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Theorem 6.8.
* [L. Le Cam, *Convergence of Estimates Under Dimensionality Restrictions*][LeCam1973]
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal unitInterval Cslib.Probability.PMF

namespace Cslib.MachineLearning.PACLearning

section AgnosticLog

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem pointCoin_apply [DecidableEq α] (x₀ : α) (p : I) (x : α) (y : Bool) :
    ((Cslib.Probability.PMF.coin p).map (x₀, ·)) (x, y) =
      if x = x₀ then Cslib.Probability.PMF.coin p y else 0 := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  by_cases hxx : x = x₀
  · subst hxx; cases y <;> simp
  · simp [hxx]

/-- Error of a single-point biased-coin label distribution `(coin p).map (x₀, ·)`. -/
private theorem pointCoin_error [Finite α] (x₀ : α) (p : I) (h : α → Bool) :
    error ((Cslib.Probability.PMF.coin p).map (x₀, ·)).toMeasure h =
      if h x₀ then ENNReal.ofReal (1 - (p : ℝ)) else ENNReal.ofReal (p : ℝ) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [error, Cslib.Probability.PMF.pmf_toMeasure_apply_eq_toOuterMeasure,
    PMF.toOuterMeasure_apply_fintype]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hsum : (∑ z : α × Bool, if h z.1 ≠ z.2 then
      ((Cslib.Probability.PMF.coin p).map (x₀, ·)) z else 0) =
      ∑ y : Bool, if h x₀ ≠ y then Cslib.Probability.PMF.coin p y else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x₀]
    · exact Finset.sum_congr rfl fun y _ => by simp
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
    · intro h0; exact absurd (Finset.mem_univ x₀) h0
  rw [hsum, Fintype.sum_bool]
  cases h x₀ <;> simp [Cslib.Probability.PMF.coin_apply]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Bhattacharyya affinity of two opposite-bias single-point coin laws `(1/2 ± ε)` equals
`√(1 - 4 ε²)`. -/
private theorem pointCoin_bhattacharyya [Finite α] (x₀ : α)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) :
    Cslib.Probability.PMF.bhattacharyya
        ((Cslib.Probability.PMF.coin ⟨1 / 2 - ε, by linarith, by linarith⟩).map (x₀, ·))
        ((Cslib.Probability.PMF.coin ⟨1 / 2 + ε, by linarith, by linarith⟩).map (x₀, ·)) =
      Real.sqrt (1 - 4 * ε ^ 2) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.bhattacharyya_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single x₀]
  · simp only [pointCoin_apply, ↓reduceIte, Fintype.sum_bool,
      Cslib.Probability.PMF.coin_apply_toReal, Bool.false_eq_true]
    have hprod : (1 / 2 - ε) * (1 / 2 + ε) = (1 - 4 * ε ^ 2) / 4 := by ring
    have hprod' : (1 - (1 / 2 - ε)) * (1 - (1 / 2 + ε)) = (1 - 4 * ε ^ 2) / 4 := by ring
    rw [hprod, hprod', Real.sqrt_div (by nlinarith : (0 : ℝ) ≤ 1 - 4 * ε ^ 2),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
  · intro h0; exact absurd (Finset.mem_univ x₀) h0

private theorem optimalError_pointCoin [Finite α] {C : ConceptClass α Bool} {x₀ : α}
    (hmem_val : ∀ b : Bool, ∃ c ∈ C, c x₀ = b) {ε : ℝ} (hε0 : 0 ≤ ε) (p : I) (b : Bool)
    (hb : (if b then 1 - (p : ℝ) else (p : ℝ)) = 1 / 2 - ε)
    (hnb : (if !b then 1 - (p : ℝ) else (p : ℝ)) = 1 / 2 + ε) :
    optimalError ((Cslib.Probability.PMF.coin p).map (x₀, ·)).toMeasure C =
      ENNReal.ofReal (1 / 2 - ε) := by
  apply le_antisymm
  · obtain ⟨c, hc, hcx⟩ := hmem_val b
    exact (iInf₂_le c hc).trans_eq (by rw [pointCoin_error, hcx]; cases b <;> simp_all)
  · refine le_iInf₂ fun h _ => ?_
    rw [pointCoin_error]
    cases hb' : b <;> cases h x₀ <;>
      simp only [hb', Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb hnb ⊢ <;>
      exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem pointCoin_leCam_lower [Finite α] {C : ConceptClass α Bool} {x₀ : α}
    {m : ℕ} {ε : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    (hmem_val : ∀ b : Bool, ∃ c ∈ C, c x₀ = b) (L : Learner α Bool m) :
    let q₀ : PMF (α × Bool) :=
      (Cslib.Probability.PMF.coin ⟨1 / 2 - (ε : ℝ), by linarith [NNReal.coe_pos.2 ε.property.1],
        by linarith [NNReal.coe_pos.2 ε.property.1]⟩).map (x₀, ·)
    let q₁ : PMF (α × Bool) :=
      (Cslib.Probability.PMF.coin ⟨1 / 2 + (ε : ℝ), by linarith [NNReal.coe_pos.2 ε.property.1],
        by linarith [NNReal.coe_pos.2 ε.property.1]⟩).map (x₀, ·)
    ENNReal.ofReal ((1 - 4 * (ε : ℝ) ^ 2) ^ m / 2) ≤
      (Measure.pi fun _ : Fin m => q₀.toMeasure)
          {S : LabeledSample α Bool m |
            optimalError q₀.toMeasure C + ↑ε.val < error q₀.toMeasure (L S)} +
        (Measure.pi fun _ : Fin m => q₁.toMeasure)
          {S : LabeledSample α Bool m |
            optimalError q₁.toMeasure C + ↑ε.val < error q₁.toMeasure (L S)} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  intro q₀ q₁
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  let pLo : I := ⟨1 / 2 - (ε : ℝ), by linarith, by linarith⟩
  let pHi : I := ⟨1 / 2 + (ε : ℝ), by linarith, by linarith⟩
  have hopt₀ : optimalError q₀.toMeasure C = ENNReal.ofReal (1 / 2 - (ε : ℝ)) :=
    optimalError_pointCoin hmem_val hε0.le pLo false rfl (by dsimp [pLo]; ring)
  have hopt₁ : optimalError q₁.toMeasure C = ENNReal.ofReal (1 / 2 - (ε : ℝ)) :=
    optimalError_pointCoin hmem_val hε0.le pHi true (by dsimp [pHi]; ring) rfl
  have hbc_iid : Cslib.Probability.PMF.bhattacharyya
      (Cslib.Probability.PMF.iid q₀ m) (Cslib.Probability.PMF.iid q₁ m) ^ 2 =
      (1 - 4 * (ε : ℝ) ^ 2) ^ m := by
    rw [Cslib.Probability.PMF.bhattacharyya_iid, pointCoin_bhattacharyya x₀ hε0.le hε, ← pow_mul,
      mul_comm m 2, pow_mul, Real.sq_sqrt (by nlinarith)]
  set E₀ : Set (LabeledSample α Bool m) :=
    {S | optimalError q₀.toMeasure C + ↑ε.val < error q₀.toMeasure (L S)}
  set E₁ : Set (LabeledSample α Bool m) :=
    {S | optimalError q₁.toMeasure C + ↑ε.val < error q₁.toMeasure (L S)}
  have hgap : ENNReal.ofReal (1 / 2 - (ε : ℝ)) + ↑ε.val < ENNReal.ofReal (1 / 2 + (ε : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ 1 / 2 - ε) hε0.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hsep (S : LabeledSample α Bool m) :
      (1 : ℝ) ≤ (if S ∈ E₀ then 1 else 0) + (if S ∈ E₁ then 1 else 0) := by
    cases hval : L S x₀
    · have hmem₁ : S ∈ E₁ := by
        simpa only [E₁, Set.mem_ofPred_eq, hopt₁, q₁, pointCoin_error, hval, Bool.false_eq_true,
          ↓reduceIte, pHi] using hgap
      simp only [hmem₁, ↓reduceIte]; split_ifs <;> norm_num
    · have hmem₀ : S ∈ E₀ := by
        have hgap₀ :
            ENNReal.ofReal (1 / 2 - (ε : ℝ)) + ↑ε.val < ENNReal.ofReal (1 - (1 / 2 - (ε : ℝ))) :=
          hgap.trans_eq (by ring_nf)
        simpa only [E₀, Set.mem_ofPred_eq, hopt₀, q₀, pointCoin_error, hval, ↓reduceIte, pLo]
          using hgap₀
      simp only [hmem₀, ↓reduceIte]; split_ifs <;> norm_num
  have hlecam := Cslib.Probability.PMF.leCam_add_ge
    (Cslib.Probability.PMF.iid q₀ m) (Cslib.Probability.PMF.iid q₁ m)
    (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num) hsep
  rw [one_mul, ← Cslib.Probability.PMF.pmf_toMeasure_toReal_eq_sum_ite,
    ← Cslib.Probability.PMF.pmf_toMeasure_toReal_eq_sum_ite,
    ← Cslib.Probability.PMF.measure_pi_toMeasure_eq_iid_toMeasure,
    ← Cslib.Probability.PMF.measure_pi_toMeasure_eq_iid_toMeasure] at hlecam
  have hreal : (1 - 4 * (ε : ℝ) ^ 2) ^ m / 2 ≤
      ((Measure.pi fun _ : Fin m => q₀.toMeasure) E₀).toReal +
        ((Measure.pi fun _ : Fin m => q₁.toMeasure) E₁).toReal :=
    (hbc_iid ▸ Cslib.Probability.PMF.one_sub_dist_ge_bhattacharyya_sq_div_two _ _).trans hlecam
  calc ENNReal.ofReal ((1 - 4 * (ε : ℝ) ^ 2) ^ m / 2)
      ≤ ENNReal.ofReal (((Measure.pi fun _ : Fin m => q₀.toMeasure) E₀).toReal +
          ((Measure.pi fun _ : Fin m => q₁.toMeasure) E₁).toReal) := ENNReal.ofReal_le_ofReal hreal
    _ = (Measure.pi fun _ : Fin m => q₀.toMeasure) E₀ +
          (Measure.pi fun _ : Fin m => q₁.toMeasure) E₁ := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Finite-domain agnostic confidence lower bound under an `AEMeasurable` dominating family `G` of
failure probabilities. -/
theorem agnostic_log_lower_bound_of_dom [Finite α] {C : ConceptClass α Bool}
    {x₀ : α} {c₀ c₁ : α → Bool} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C) (hdiff : c₀ x₀ ≠ c₁ x₀)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (A : Ω → Learner α Bool m) (G : Measure (α × Bool) → Ω → ℝ≥0∞)
    (hG : ∀ (D : Measure (α × Bool)) [IsProbabilityMeasure D],
      AEMeasurable (G D) Q ∧ (∫⁻ ω, G D ω ∂Q ≤ ↑δ.val) ∧
      ∀ ω, (Measure.pi fun _ : Fin m => D)
        {S : LabeledSample α Bool m | optimalError D C + ↑ε.val < error D (A ω S)} ≤ G D ω) :
    Real.log (1 / (4 * (δ : ℝ))) / (8 * (ε : ℝ) ^ 2) ≤ m := by
  classical
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  have hδ0 : (0 : ℝ) < δ := NNReal.coe_pos.2 δ.property.1
  have hmem_val : ∀ b : Bool, ∃ c ∈ C, c x₀ = b := fun b => by
    cases h0 : c₀ x₀ <;> cases h1 : c₁ x₀
    · exact absurd (h0.trans h1.symm) hdiff
    · cases b <;> [exact ⟨c₀, hc₀, h0⟩; exact ⟨c₁, hc₁, h1⟩]
    · cases b <;> [exact ⟨c₁, hc₁, h1⟩; exact ⟨c₀, hc₀, h0⟩]
    · exact absurd (h0.trans h1.symm) hdiff
  let _ : Fintype α := Fintype.ofFinite α
  let q₀ : PMF (α × Bool) :=
    (Cslib.Probability.PMF.coin ⟨1 / 2 - (ε : ℝ), by linarith, by linarith⟩).map (x₀, ·)
  let q₁ : PMF (α × Bool) :=
    (Cslib.Probability.PMF.coin ⟨1 / 2 + (ε : ℝ), by linarith, by linarith⟩).map (x₀, ·)
  have hG₀ := hG q₀.toMeasure
  have hG₁ := hG q₁.toMeasure
  have hle_2δ : (1 - 4 * (ε : ℝ) ^ 2) ^ m / 2 ≤ 2 * (δ : ℝ) := by
    refine two_point_lintegral_le Q hδ0.le hG₀.1 hG₁.1
      (by simpa [ENNReal.ofReal_coe_nnreal] using hG₀.2.1)
      (by simpa [ENNReal.ofReal_coe_nnreal] using hG₁.2.1) fun ω => ?_
    exact (pointCoin_leCam_lower hε hmem_val (A ω)).trans
      (add_le_add (hG₀.2.2 ω) (hG₁.2.2 ω))
  have h1 := (Real.exp_neg_le_one_sub_div_two (x := 8 * (ε : ℝ) ^ 2) (by positivity)
    (by nlinarith)).trans_eq (show 1 - 8 * (ε : ℝ) ^ 2 / 2 = 1 - 4 * (ε : ℝ) ^ 2 by ring)
  have h2 : Real.exp (-(8 * (ε : ℝ) ^ 2)) ^ m ≤ 4 * (δ : ℝ) :=
    (pow_le_pow_left₀ (Real.exp_nonneg _) h1 m).trans (by linarith)
  real_log [h2]

/-- Single-point agnostic confidence lower bound `Ω(log (1 / δ) / ε²)` on arbitrary domains via
restriction to `{x₀}`. -/
theorem agnostic_log_lower_bound_of_point_randomized.{u} {C : ConceptClass α Bool}
    {x₀ : α} {c₀ c₁ : α → Bool} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C) (hdiff : c₀ x₀ ≠ c₁ x₀)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    Real.log (1 / (4 * (δ : ℝ))) / (8 * (ε : ℝ) ^ 2) ≤ m := by
  set s : Set α := {x₀}
  have hs_fin : s.Finite := Set.toFinite s
  let _ : Fintype s := hs_fin.fintype
  have hlearn' : IsRPACLearnerFor.{_, _, u} m ε δ (restrictDomain C s) Set.univ :=
    hlearn.restrictDomain fun _ _ => Set.mem_univ _
  obtain ⟨Ω, _, Q, _, A, hA⟩ := hlearn'
  exact agnostic_log_lower_bound_of_dom (x₀ := (⟨x₀, rfl⟩ : s))
    (mem_restrictDomain.mpr ⟨c₀, hc₀, rfl⟩) (mem_restrictDomain.mpr ⟨c₁, hc₁, rfl⟩)
    hdiff hε Q A _ fun D _ =>
      ⟨(hA D (Set.mem_univ _)).1, (hA D (Set.mem_univ _)).2, fun _ => le_rfl⟩

/-- **Agnostic confidence lower bound from a nonempty shattered set**: if `C` shatters a nonempty
finite set `W`, every randomized agnostic `(ε, δ)`-PAC learner (`ε ≤ 1 / 4`) uses at least
`log (1 / (4 δ)) / (8 ε²)` examples. -/
theorem agnostic_log_lower_bound_of_setShatters_randomized.{u} {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W) (hWne : W.Nonempty)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    Real.log (1 / (4 * (δ : ℝ))) / (8 * (ε : ℝ) ^ 2) ≤ m := by
  obtain ⟨x₀, hx₀⟩ := hWne
  obtain ⟨c₀, hc₀, h0⟩ := hW ∅ (Set.empty_subset _)
  obtain ⟨c₁, hc₁, h1⟩ := hW {x₀} (Set.singleton_subset_iff.mpr hx₀)
  have hc0_x₀ : c₀ x₀ = false :=
    Bool.eq_false_iff.mpr fun hc => Set.notMem_empty _ ((eval_eq_bool_of_inter_eq h0 hx₀).mp hc)
  have hc1_x₀ : c₁ x₀ = true := (eval_eq_bool_of_inter_eq h1 hx₀).mpr rfl
  exact agnostic_log_lower_bound_of_point_randomized hc₀ hc₁ (by rw [hc0_x₀, hc1_x₀]; decide)
    hε hlearn

end AgnosticLog

end Cslib.MachineLearning.PACLearning
