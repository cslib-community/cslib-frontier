/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.Measure
public import CslibFrontier.Probability.DifferentialEntropy.Extended
import CslibFrontier.Probability.DifferentialEntropy.Chain
import CslibFrontier.Foundations.MeasureTheory.Measure.ProdDensity
import CslibFrontier.Probability.Divergence.LogRatio
import CslibFrontier.Probability.Entropy.Infinite
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Mutual information from differential entropies

Separating the positive and negative log-density integrals before summing lets
the entropy deficit be infinite. The marginal entropies must be defined and
above negative infinity, and the joint entropy defined and below positive
infinity. The joint upper bound alone would allow opposite infinite marginals.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 44, Theorem 3.4(d).
-/

public section

namespace Cslib.Probability

open Cslib.ForMathlib.MeasureTheory.Measure
open MeasureTheory InformationTheory
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma llr_parts {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : P ≪ Q) :
    (∫⁻ x, ENNReal.ofReal (-llr P Q x) ∂P) ≠ ⊤ ∧
    (∫⁻ x, ENNReal.ofReal (llr P Q x) ∂P) =
      klDiv P Q + ∫⁻ x, ENNReal.ofReal (-llr P Q x) ∂P := by
  have h₁ : logRatioPos P Q Q =ᵐ[P] fun x => ENNReal.ofReal (llr P Q x) := by
    filter_upwards [h.ae_le Q.rnDeriv_self, Measure.rnDeriv_pos h,
      h.ae_le (Measure.rnDeriv_ne_top P Q)] with x hq hp ht
    rw [logRatioPos_eq, hq, div_one, ENNReal.log_pos_real hp.ne' ht]
    rfl
  have h₂ : logRatioPos Q P Q =ᵐ[P] fun x => ENNReal.ofReal (-llr P Q x) := by
    filter_upwards [h.ae_le Q.rnDeriv_self, Measure.rnDeriv_pos h,
      h.ae_le (Measure.rnDeriv_ne_top P Q)] with x hq hp ht
    rw [logRatioPos_eq, hq, one_div, ENNReal.log_inv, ENNReal.log_pos_real hp.ne' ht]
    rfl
  rw [← lintegral_congr_ae h₁, ← lintegral_congr_ae h₂]
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_logRatioPos_reverse_le_exp_neg_one h Q), lintegral_logRatioPos_eq h⟩

private lemma balance (P : Measure α) {i x y j : α → ℝ}
    (hx : Measurable x) (hy : Measurable y) (hj : Measurable j)
    (he : ∀ᵐ z ∂P, i z + x z + y z = j z) :
    (∫⁻ z, ENNReal.ofReal (i z) ∂P) + (∫⁻ z, ENNReal.ofReal (x z) ∂P) +
      (∫⁻ z, ENNReal.ofReal (y z) ∂P) + (∫⁻ z, ENNReal.ofReal (-j z) ∂P) =
    (∫⁻ z, ENNReal.ofReal (-i z) ∂P) + (∫⁻ z, ENNReal.ofReal (-x z) ∂P) +
      (∫⁻ z, ENNReal.ofReal (-y z) ∂P) + (∫⁻ z, ENNReal.ofReal (j z) ∂P) := by
  iterate 6 rw [← lintegral_add_right _ (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [he] with z hz
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  iterate 6 rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_ofReal']
  have ha (a : ℝ) : max a 0 - max (-a) 0 = a := by grind
  linarith only [hz, ha (i z), ha (x z), ha (y z), ha (j z)]

private lemma deficit {d a b c u v w : ℝ≥0∞} {x y j : EReal}
    (he : d + a + b + c = u + v + w)
    (hx : (if u = ⊤ ∧ a = ⊤ then none else some ((u : EReal) - a)) = some x)
    (hy : (if v = ⊤ ∧ b = ⊤ then none else some ((v : EReal) - b)) = some y)
    (hj : (if c = ⊤ ∧ w = ⊤ then none else some ((c : EReal) - w)) = some j)
    (hx' : x ≠ ⊥) (hy' : y ≠ ⊥) (hj' : j ≠ ⊤) :
    (d : EReal) = x + y - j := by
  have aux {r s : ℝ≥0∞} {t : EReal}
      (h : (if r = ⊤ ∧ s = ⊤ then none else some ((r : EReal) - s)) = some t)
      (ht : t ≠ ⊥) : s ≠ ⊤ := by
    rintro rfl
    split at h
    · contradiction
    · simp only [EReal.coe_ennreal_top, EReal.sub_top, Option.some.injEq] at h
      exact ht h.symm
  have ha := aux hx hx'
  have hb := aux hy hy'
  have hc : c ≠ ⊤ := by
    rintro rfl
    by_cases hw : w = ⊤
    · simp [hw] at hj
    · simp only [hw, and_false, ↓reduceIte, EReal.coe_ennreal_top,
        ← EReal.coe_ennreal_toReal hw, EReal.top_sub_coe, Option.some.injEq] at hj
      exact hj' hj.symm
  simp only [ha, hb, hc, and_false, false_and, ↓reduceIte, Option.some.injEq] at hx hy hj
  subst x y j
  have h := congrArg (fun n : ℝ≥0∞ => (n : EReal)) he
  simp only [EReal.coe_ennreal_add] at h
  rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb,
    ← EReal.coe_ennreal_toReal hc] at h ⊢
  rw [sub_eq_add_neg, EReal.neg_sub (.inl (by simp)) (.inl (by simp))]
  calc
    _ = ((((d : EReal) + a.toReal + b.toReal + c.toReal) - c.toReal) - b.toReal) -
        a.toReal := by simp only [EReal.add_sub_cancel_right]
    _ = _ := by
      rw [h]
      simp only [sub_eq_add_neg, ← EReal.coe_neg]
      ac_rfl

/-- The entropy deficit in nats, including infinite information. Opposite infinite
marginal entropies would make the sum undefined. If the joint law lacks a
density, both sides are infinite under the stated marginal hypotheses. -/
theorem measureMutualInfo_eq_entropy_deficit {P : Measure (α × β)} [IsProbabilityMeasure P]
    {μ : Measure α} [SigmaFinite μ] {ν : Measure β} [SigmaFinite ν]
    {x y j : EReal}
    (hx : extendedDiffEntropy P.fst μ = some x) (hy : extendedDiffEntropy P.snd ν = some y)
    (hj : extendedDiffEntropy P (μ.prod ν) = some j)
    (hx' : x ≠ ⊥) (hy' : y ≠ ⊥) (hj' : j ≠ ⊤) :
    (measureMutualInfo P : EReal) = x + y - j := by
  by_cases h : P ≪ μ.prod ν
  case neg =>
    have hf := absolutelyContinuous_of_extendedDiffEntropy hx hx'
    have hs := absolutelyContinuous_of_extendedDiffEntropy hy hy'
    have hjb := Option.some.inj (hj.symm.trans (extendedDiffEntropy_of_not_ac h))
    rw [measureMutualInfo, klDiv_of_not_ac (fun ha => h (ha.trans (hf.prod hs))), hjb,
      EReal.coe_ennreal_top, EReal.sub_bot (EReal.add_ne_bot_iff.mpr ⟨hx', hy'⟩)]
  obtain ⟨hs, hc⟩ := absolutelyContinuous_prod_snd h
  obtain ⟨hf, hp, hl⟩ := llr_prod_fst hc
  have he := balance P (i := llr P (P.fst.prod P.snd))
    ((measurable_llr P.fst μ).comp measurable_fst)
    ((measurable_llr P.snd ν).comp measurable_snd) (measurable_llr P (μ.prod ν)) (by
      filter_upwards [hl, llr_joint_eq_add hc hs] with z hz hz'
      simp only [hz, hz', Function.comp_apply, sub_add_cancel])
  obtain ⟨ht, hi⟩ := llr_parts hp
  rw [hi, add_comm (klDiv _ _), add_assoc, add_assoc, add_assoc, add_assoc, add_assoc,
    ENNReal.add_right_inj ht] at he
  rw [extendedDiffEntropy_eq_expectation hf] at hx
  rw [extendedDiffEntropy_eq_expectation hs] at hy
  rw [extendedDiffEntropy_eq_expectation h] at hj
  refine deficit ?_ hx hy hj hx' hy' hj'
  unfold Measure.fst Measure.snd
  iterate 4 rw [lintegral_map (by fun_prop) (by fun_prop)]
  simp only [add_assoc]
  exact he

/-- Taking the observation law as its own reference leaves the marginal
differential entropy minus the conditional one, including infinite information. -/
theorem measureMutualInfo_eq_sub_conditionalDiffEntropy {P : Measure (α × β)}
    [IsProbabilityMeasure P] {μ : Measure α} [SigmaFinite μ]
    {x j : EReal} (hx : extendedDiffEntropy P.fst μ = some x)
    (hj : conditionalDiffEntropy P μ = some j) (hx' : x ≠ ⊥) (hj' : j ≠ ⊤) :
    (measureMutualInfo P : EReal) = x - j := by
  have hs : extendedDiffEntropy P.snd P.snd = some 0 := by
    rw [extendedDiffEntropy_eq_expectation .rfl]
    have hz (f : ℝ → ℝ) (hf : f 0 = 0) :
        ∫⁻ z, ENNReal.ofReal (f (Real.log (P.snd.rnDeriv P.snd z).toReal)) ∂P.snd = 0 := by
      rw [← lintegral_zero (μ := P.snd)]
      apply lintegral_congr_ae
      filter_upwards [P.snd.rnDeriv_self] with z h using by simp [h, hf]
    simp only [hz Neg.neg neg_zero, hz (fun x => x) rfl, ENNReal.zero_ne_top,
      false_and, ↓reduceIte, EReal.coe_ennreal_zero, sub_zero]
  simpa only [add_zero] using measureMutualInfo_eq_entropy_deficit hx hs hj hx'
    (by simp) hj'

section Rectangles

open Set Function

private lemma intervals_of_length (w : ℕ → ℝ) :
    ∃ A : ℕ → Set ℝ, (∀ n, MeasurableSet (A n)) ∧ Pairwise (Disjoint on A) ∧
      ∀ n, volume (A n) = ENNReal.ofReal (w n) := by
  let s := fun n => ∑ i ∈ Finset.range n, max (w i) 0
  have hm : Monotone s := monotone_nat_of_le_succ fun n => by
    simp [s, Finset.sum_range_succ]
  refine ⟨fun n => Ico (s n) (s (n + 1)), fun _ => measurableSet_Ico, ?_, ?_⟩
  · intro i j h
    apply Ico_disjoint_Ico.mpr
    rcases h.lt_or_gt with h | h
    · exact (min_le_left _ _).trans ((hm h).trans (le_max_right _ _))
    exact (min_le_right _ _).trans ((hm h).trans (le_max_left _ _))
  intro n
  simp [Real.volume_Ico, s, Finset.sum_range_succ]

private lemma rectangle_moment {A B : ℕ → Set ℝ} (ha : ∀ n, MeasurableSet (A n))
    (hb : ∀ n, MeasurableSet (B n)) (hd : Pairwise (Disjoint on A))
    (g : ℝ≥0∞ → ℝ≥0∞) (hg : Measurable g) :
    let P := (volume.prod volume).restrict (⋃ n, A n ×ˢ B n)
    ∫⁻ x, g (P.fst.rnDeriv volume x) ∂P.fst =
      ∑' n, g (volume (B n)) * (volume (A n) * volume (B n)) := by
  intro P
  let S := ⋃ n, A n ×ˢ B n
  have hs : MeasurableSet S := MeasurableSet.iUnion fun n => (ha n).prod (hb n)
  let f := fun x => volume (Prod.mk x ⁻¹' S)
  have hf : Measurable f := measurable_measure_prodMk_left hs
  have he : P.fst = volume.withDensity f := by
    ext t ht
    rw [Measure.fst_apply ht, withDensity_apply _ ht, ← lintegral_indicator ht]
    unfold P
    rw [Measure.restrict_apply (measurable_fst ht),
      Measure.prod_apply ((measurable_fst ht).inter hs)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ t <;> simp [hx, f, S, preimage]
  have hder : P.fst.rnDeriv volume =ᵐ[P.fst] f := by
    rw [he]
    exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.rnDeriv_withDensity _ hf)
  rw [lintegral_congr_ae (hder.mono fun _ h => congrArg g h), Measure.fst,
    lintegral_map (show Measurable (fun x => g (f x)) from hg.comp hf) measurable_fst]
  have hdis : Pairwise (Disjoint on fun n => A n ×ˢ B n) :=
    fun _ _ hij => disjoint_left.mpr fun _ hx hy => disjoint_left.mp (hd hij) hx.1 hy.1
  unfold P
  rw [lintegral_iUnion (fun n => (ha n).prod (hb n)) hdis]
  refine tsum_congr fun n => ?_
  have hsec (z : ℝ × ℝ) (hz : z ∈ A n ×ˢ B n) : Prod.mk z.1 ⁻¹' S = B n := by
    ext y
    simp only [S, mem_preimage, mem_iUnion, mem_prod]
    constructor
    · rintro ⟨k, hk, hy⟩
      have he : k = n := Classical.byContradiction fun h => disjoint_left.mp (hd h) hk hz.1
      exact he ▸ hy
    exact fun h => ⟨n, hz.1, h⟩
  rw [← Measure.prod_prod, ← setLIntegral_const]
  exact setLIntegral_congr_fun ((ha n).prod (hb n)) fun z hz => by
    simp [f, hsec z hz]

/-- Original counterexample to the finiteness proviso of Theorem 3.4(d).
A uniform density on disjoint rectangles of side lengths `p n ^ 2` and
`(p n)⁻¹` has joint entropy zero but opposite infinite marginal entropies.
The rectangle areas form a discrete law of infinite Shannon entropy. -/
theorem exists_opposite_marginal_entropies :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P),
      P ≪ volume.prod volume ∧ extendedDiffEntropy P (volume.prod volume) = some 0 ∧
      extendedDiffEntropy P.fst volume = some ⊥ ∧ extendedDiffEntropy P.snd volume = some ⊤ := by
  obtain ⟨p, _, _, _, hp⟩ := PMF.exists_logTail_extendedEntropy_eq_top
  obtain ⟨A, ha, da, wa⟩ := intervals_of_length fun n => (p n).toReal ^ 2
  obtain ⟨B, hb, db, wb⟩ := intervals_of_length fun n => (p n).toReal⁻¹
  have hw (n : ℕ) : volume (A n) * volume (B n) = p n := by
    by_cases h : p n = 0
    · simp [wa, wb, h]
    rw [wa, wb, ← ENNReal.ofReal_mul (sq_nonneg _), sq, mul_assoc,
      mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨h, p.apply_ne_top _⟩), mul_one,
      ENNReal.ofReal_toReal (p.apply_ne_top n)]
  let S := ⋃ n, A n ×ˢ B n
  let P := (volume.prod volume).restrict S
  have hs : MeasurableSet S := MeasurableSet.iUnion fun n => (ha n).prod (hb n)
  have hac : P ≪ volume.prod volume := Measure.restrict_le_self.absolutelyContinuous
  have hprob : IsProbabilityMeasure P := by
    constructor
    rw [Measure.restrict_apply_univ, measure_iUnion _ (fun n => (ha n).prod (hb n))]
    · simp only [Measure.prod_prod, hw, PMF.tsum_coe]
    exact fun _ _ h => disjoint_left.mpr fun _ hx hy => disjoint_left.mp (da h) hx.1 hy.1
  refine ⟨P, hprob, hac, ?_, ?_⟩
  · have he : P.rnDeriv (volume.prod volume) =ᵐ[P] 1 := by
      filter_upwards [hac.ae_le (Measure.rnDeriv_restrict_self _ hs),
        ae_restrict_mem hs] with z hz hm
      exact hz.trans (indicator_of_mem hm _)
    rw [extendedDiffEntropy_eq_expectation hac]
    simp [lintegral_congr_ae (μ := P) (f := fun z =>
      ENNReal.ofReal (-Real.log (P.rnDeriv (volume.prod volume) z).toReal))
      (g := fun _ => 0) (he.mono fun z h => by simp [h]),
      lintegral_congr_ae (μ := P) (f := fun z =>
      ENNReal.ofReal (Real.log (P.rnDeriv (volume.prod volume) z).toReal))
      (g := fun _ => 0) (he.mono fun z h => by simp [h])]
  have hsum (c : ℝ) :
      (∑' n, ENNReal.ofReal (c * -Real.log (p n).toReal) * p n) =
        ENNReal.ofReal (c * Real.log 2) * ⊤ := by
    rw [← hp, PMF.extendedEntropy_eq_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul' (PMF.surprisal_nonneg _ _),
      PMF.surprisal, Real.logb, mul_assoc, mul_neg (Real.log 2),
      mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', mul_comm]
  have hrev : (volume.prod volume).restrict (⋃ n, B n ×ˢ A n) = P.map Prod.swap := by
    conv_rhs =>
      unfold P
      rw [show S = Prod.swap ⁻¹' (⋃ n, B n ×ˢ A n) by ext; simp [S]]
      rw [← Measure.restrict_map measurable_swap
        (MeasurableSet.iUnion fun n => (hb n).prod (ha n)), Measure.prod_swap]
  have hpos := hsum 1
  have hneg := hsum (-1)
  have htwo := hsum 2
  have hnegTwo := hsum (-2)
  have hl := Real.log_pos one_lt_two
  have hf : P.fst ≪ volume :=
    (hac.map measurable_fst).trans Measure.quasiMeasurePreserving_fst.absolutelyContinuous
  have ht : P.snd ≪ volume :=
    (hac.map measurable_snd).trans Measure.quasiMeasurePreserving_snd.absolutelyContinuous
  constructor
  · rw [extendedDiffEntropy_eq_expectation hf]
    have h₁ := rectangle_moment ha hb da (fun t => ENNReal.ofReal (-Real.log t.toReal))
      (by fun_prop)
    have h₂ := rectangle_moment ha hb da (fun t => ENNReal.ofReal (Real.log t.toReal))
      (by fun_prop)
    simp only [hw] at h₁ h₂
    simp only [wb, ENNReal.toReal_ofReal (inv_nonneg.mpr ENNReal.toReal_nonneg),
      Real.log_inv, neg_neg, neg_mul, one_mul] at h₁ h₂ hpos hneg
    rw [h₁, h₂, hpos, hneg]
    rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hl.le),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hl).ne']
    simp
  rw [extendedDiffEntropy_eq_expectation ht]
  have h₁ := rectangle_moment hb ha db (fun t => ENNReal.ofReal (-Real.log t.toReal))
    (by fun_prop)
  have h₂ := rectangle_moment hb ha db (fun t => ENNReal.ofReal (Real.log t.toReal))
    (by fun_prop)
  have hw' (n : ℕ) := (mul_comm _ _).trans (hw n)
  simp only [hrev, Measure.fst_map_swap, hw'] at h₁ h₂
  simp only [wa, ENNReal.toReal_ofReal (sq_nonneg _),
    Real.log_pow, Nat.cast_ofNat, neg_mul, mul_neg, neg_neg] at h₁ h₂ htwo hnegTwo
  rw [h₁, h₂, htwo, hnegTwo]
  have hl₂ : 0 < 2 * Real.log 2 := by positivity
  rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hl₂.le),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hl₂).ne']
  simp

/-- Original counterexample to the conditional proviso in Theorem 3.4(d).
An independent observation leaves both entropies at negative infinity,
so their difference is undefined even though the information is zero. -/
theorem exists_independent_bot_conditionalDiffEntropy :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P),
      P ≪ volume.prod P.snd ∧ measureMutualInfo P = 0 ∧
      extendedDiffEntropy P.fst volume = some ⊥ ∧ conditionalDiffEntropy P volume = some ⊥ := by
  obtain ⟨P, hP, hac, _, hx, _⟩ := exists_opposite_marginal_entropies
  have hf : P.fst ≪ volume :=
    (hac.map measurable_fst).trans Measure.quasiMeasurePreserving_fst.absolutelyContinuous
  refine ⟨P.fst.prod P.snd, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [Measure.snd_prod]
    exact hf.prod .rfl
  · simp [measureMutualInfo_eq_zero_iff]
  · simpa only [Measure.fst_prod] using hx
  rwa [conditionalDiffEntropy_prod]

end Rectangles

end Cslib.Probability
