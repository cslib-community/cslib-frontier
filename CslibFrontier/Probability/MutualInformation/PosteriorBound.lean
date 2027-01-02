/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.RadonNikodym
import CslibFrontier.Probability.Divergence.LogRatio
import CslibFrontier.Probability.Entropy.Infinite
import CslibFrontier.Probability.ChangeOfMeasure
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Lower bounds from a proposed posterior

Use the joint law in observation-first order. Under finite information,
the posterior density relative to the input marginal gives the optimal
logarithmic score. A candidate may vanish on a set of positive joint
probability, so the score can be negative infinity. At infinite information the expectation
need not exist, as shown by the countable counterexample below.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 4.4, p. 70.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Measure (Y × X)) [IsProbabilityMeasure P] (κ : Kernel Y X) [IsMarkovKernel κ]

section

variable [MeasurableSpace.CountableOrCountablyGenerated Y X]

/-- Expected log density of a proposed posterior relative to the input
marginal, in nats. At infinite information the positive and negative
parts can both be infinite. Only use the difference when defined. -/
@[expose] noncomputable def posteriorLogScore : EReal :=
  let L := fun p : Y × X => ENNReal.log (κ.rnDeriv (Kernel.const Y P.snd) p.1 p.2)
  ((∫⁻ p, (L p).toENNReal ∂P) : EReal) - (∫⁻ p, (-L p).toENNReal ∂P)

private lemma score_parts (h : measureMutualInfo P ≠ ⊤) :
    let L := fun p : Y × X => ENNReal.log (κ.rnDeriv (Kernel.const Y P.snd) p.1 p.2)
    let a := ∫⁻ p, (L p).toENNReal ∂P
    let b := ∫⁻ p, (-L p).toENNReal ∂P
    a ≠ ⊤ ∧ a + klDiv P (P.fst ⊗ₘ κ) = b + measureMutualInfo P := by
  intro L a b
  let Q := P.fst.prod P.snd
  let R := P.fst ⊗ₘ κ
  have hp : P ≪ Q := (klDiv_ne_top_iff.mp h).1
  have he : R.rnDeriv Q =ᵐ[Q] fun p => κ.rnDeriv (Kernel.const Y P.snd) p.1 p.2 := by
    unfold R Q
    rw [← Measure.compProd_const]
    exact rnDeriv_measure_compProd_right _ _ _
  have ha : a = ∫⁻ p, logRatioPos R Q Q p ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hp.ae_le he, hp.ae_le Q.rnDeriv_self] with p hv hu
    simp [L, logRatioPos_eq, hu, hv]
  have hb : b = ∫⁻ p, logRatioPos Q R Q p ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hp.ae_le he, hp.ae_le Q.rnDeriv_self] with p hv hu
    simp [L, logRatioPos_eq, hu, hv, ENNReal.log_inv]
  obtain ⟨hf, hd⟩ := lintegral_logRatioPos_difference (Q := Q) (R := R) hp (.inl h)
  rw [← ha, ← hb] at hf hd
  refine ⟨hf.elim id fun hn => ?_, hd⟩
  have hi : klDiv P Q ≠ ⊤ := h
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hn, hi⟩) (hd ▸ le_self_add)

private lemma gap {a b i d : ℝ≥0∞} (ha : a ≠ ⊤) (hi : i ≠ ⊤) (he : a + d = b + i) :
    (a : EReal) - b = (i : EReal) - d := by
  by_cases hd : d = ⊤
  · have hb : b = ⊤ := by
      by_contra hn
      exact (ENNReal.add_ne_top.mpr ⟨hn, hi⟩) (by rw [← he, hd, add_top])
    simp [hd, hb, sub_eq_add_neg]
  have hb := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ha, hd⟩)
    (show b ≤ a + d by rw [he]; exact le_self_add)
  have h := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add ha hd, ENNReal.toReal_add hb hi] at h
  rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb,
    ← EReal.coe_ennreal_toReal hi, ← EReal.coe_ennreal_toReal hd, ← EReal.coe_sub,
    ← EReal.coe_sub]
  congr 1
  linarith

/-- Equation (4.8). The gap is the divergence from the proposed joint law.
For arbitrary proposals the density is that of the absolutely continuous
part relative to the input marginal. Infinite mismatch gives score minus infinity. -/
theorem posteriorLogScore_eq_sub (h : measureMutualInfo P ≠ ⊤) :
    posteriorLogScore P κ = (measureMutualInfo P : EReal) - klDiv P (P.fst ⊗ₘ κ) :=
  gap (score_parts P κ h).1 h (score_parts P κ h).2

/-- Theorem 4.4. Any proposed posterior gives a lower bound on information.
At infinite information this comparison is automatic for every defined score. -/
theorem posteriorLogScore_le :
    posteriorLogScore P κ ≤ (measureMutualInfo P : EReal) := by
  by_cases h : measureMutualInfo P = ⊤
  · simp [h]
  rw [posteriorLogScore_eq_sub P κ h]
  rw [sub_eq_add_neg]
  apply add_le_of_nonpos_right
  simpa only [neg_zero] using EReal.neg_le_neg_iff.mpr
    (EReal.coe_ennreal_nonneg (klDiv P (P.fst ⊗ₘ κ)))

end

/-- The supremum in (4.7) is attained by the conditional kernel. -/
theorem isGreatest_posteriorLogScore [StandardBorelSpace X]
    (h : measureMutualInfo P ≠ ⊤) :
    IsGreatest {r | ∃ η : Kernel Y X, IsMarkovKernel η ∧
      (∀ᵐ y ∂P.fst, η y ≪ P.snd) ∧ r = posteriorLogScore P η} (measureMutualInfo P : EReal) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure P.snd
  constructor
  · have hk : ∀ᵐ y ∂P.fst, P.condKernel y ≪ P.snd := by
      have hp : P ≪ P.fst.prod P.snd := (klDiv_ne_top_iff.mp h).1
      rw [← Measure.compProd_const] at hp
      exact Measure.absolutelyContinuous_compProd_right_iff.mp
        (show P.fst ⊗ₘ P.condKernel ≪ P.fst ⊗ₘ Kernel.const Y P.snd by
          rw [Measure.disintegrate]; exact hp)
    refine ⟨P.condKernel, inferInstance, hk, ?_⟩
    rw [posteriorLogScore_eq_sub P _ h, Measure.disintegrate, klDiv_self,
      EReal.coe_ennreal_zero, sub_zero]
  rintro _ ⟨η, hη, _, rfl⟩
  exact posteriorLogScore_le P η

-- At infinite information, the expectation in the first claim of Theorem 4.4
-- need not exist. Copy a source of infinite entropy and deliberately predict
-- the wrong symbol at one atom. The negative part has infinite mass without
-- changing the divergence of the remaining positive scores.
private example :
    ∃ (P : Measure (ℕ × ℕ)) (K : Kernel ℕ ℕ), IsProbabilityMeasure P ∧ IsMarkovKernel K ∧
      (∀ᵐ y ∂P.fst, K y ≪ P.snd) ∧ measureMutualInfo P = ⊤ ∧
      let L := fun p : ℕ × ℕ => ENNReal.log (K.rnDeriv (Kernel.const ℕ P.snd) p.1 p.2)
      (∫⁻ p, (L p).toENNReal ∂P) = ⊤ ∧ (∫⁻ p, (-L p).toENNReal ∂P) = ⊤ := by
  obtain ⟨q, c, hc, hq, hd⟩ := PMF.exists_logTail_extendedEntropy_eq_top
  have pos (n : ℕ) (hn : 1 < n) : q n ≠ 0 := by
    apply (ENNReal.toReal_pos_iff.mp _).1.ne'
    rw [hq]
    have := Real.log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)
    positivity
  have h₂ := pos 2 (by decide)
  have mass (n : ℕ) : q.toMeasure {n} = q n :=
    q.toMeasure_apply_singleton n (measurableSet_singleton _)
  let f := fun n : ℕ => if n = 2 then 3 else n
  let K := Kernel.deterministic f (measurable_of_countable _)
  let P := q.toMeasure.map (fun n => (id n, id n))
  have hf : P.fst = q.toMeasure := by
    unfold P
    rw [Measure.fst_map_prodMk measurable_id measurable_id, Measure.map_id]
  have hs : P.snd = q.toMeasure := by
    unfold P
    rw [Measure.snd_map_prodMk measurable_id measurable_id, Measure.map_id]
  have hk (n : ℕ) (hn : q n ≠ 0) : K n ≪ q.toMeasure := by
    unfold K
    rw [Kernel.deterministic_apply]
    refine (klDiv_ne_top_iff.mp (klDiv_dirac_ne_top ?_)).1
    rw [mass]
    by_cases h : n = 2
    · simpa [f, h] using pos 3 (by decide)
    simpa [f, h] using hn
  have ha : ∀ᵐ y ∂P.fst, K y ≪ P.snd := by
    simpa only [hf, hs, ae_iff_of_countable, mass] using hk
  let L := fun p : ℕ × ℕ => ENNReal.log (K.rnDeriv (Kernel.const ℕ P.snd) p.1 p.2)
  have he (n : ℕ) (hn : q n ≠ 0) : L (n, n) =
      if n = 2 then ⊥ else -ENNReal.log (q n) := by
    let η := Kernel.const ℕ P.snd
    have h : K n ≪ η n := by simpa [η, hs] using hk n hn
    have hr := Kernel.setLIntegral_rnDeriv h (measurableSet_singleton n)
    rw [lintegral_singleton, show η n = q.toMeasure by simp [η, hs],
      mass] at hr
    change ENNReal.log (K.rnDeriv η n n) = _
    rw [← ENNReal.mul_div_cancel_right hn (q.apply_ne_top n) (a := K.rnDeriv η n n), hr]
    by_cases e : n = 2
    · subst n
      simp [K, Kernel.deterministic_apply, f]
    simp [K, Kernel.deterministic_apply, f, e, ENNReal.log_inv]
  have hi : (∫⁻ p, (L p).toENNReal ∂P) = ⊤ := by
    unfold P
    rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _),
      lintegral_countable']
    simp only [mass, id_eq]
    have hlog := Real.log_pos one_lt_two
    have ht : PMF.extendedEntropy q * ENNReal.ofReal (Real.log 2) = ⊤ := by
      rw [hd, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hlog).ne']
    rw [PMF.extendedEntropy_eq_tsum, ← ENNReal.tsum_mul_right, tsum_eq_add_tsum_ite 2] at ht
    apply top_unique
    have hn := ENNReal.mul_ne_top (ENNReal.mul_ne_top (q.apply_ne_top 2)
      (ENNReal.ofReal_ne_top (r := PMF.surprisal q 2))) (ENNReal.ofReal_ne_top (r := Real.log 2))
    refine le_trans (le_of_eq ((ENNReal.add_eq_top.mp ht).resolve_left hn).symm) ?_
    refine tsum_le_tsum fun n => ?_
    split_ifs with h
    · exact zero_le
    by_cases hn : q n = 0
    · simp [hn]
    rw [he n hn, ite_eq_right h, ENNReal.log_pos_real hn (q.apply_ne_top n), ← EReal.coe_neg,
      EReal.real_coe_toENNReal, mul_assoc, ← ENNReal.ofReal_mul (PMF.surprisal_nonneg _ _),
      PMF.surprisal, Real.logb, neg_mul, div_mul_cancel₀ _ hlog.ne', mul_comm]
  refine ⟨P, K, inferInstance, inferInstance, ha, ?_, hi, ?_⟩
  · by_contra h
    exact (score_parts P K h).1 hi
  · unfold P
    rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _), lintegral_countable']
    apply top_unique
    refine le_trans ?_ (le_tsum _ 2)
    change ⊤ ≤ (-L (2, 2)).toENNReal * q.toMeasure {2}
    simp [he 2 h₂, mass, ENNReal.top_mul h₂]

end Cslib.Probability
