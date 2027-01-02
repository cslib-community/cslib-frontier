/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Probability.Divergence.Variational
import CslibFrontier.Probability.Divergence.Likelihood

/-!
# The Gibbs variational principle with extended potentials
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : X → EReal}

omit [IsProbabilityMeasure Q] in
private lemma normalize_prob {d : X → ℝ≥0∞} (hm : Measurable d)
    (hz : ∫⁻ x, d x ∂Q ≠ ⊤) (h₀ : ∫⁻ x, d x ∂Q ≠ 0) :
    IsProbabilityMeasure (Q.withDensity fun x => d x / ∫⁻ y, d y ∂Q) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simp only [div_eq_mul_inv, lintegral_mul_const _ hm, ENNReal.mul_inv_cancel h₀ hz]

omit [IsProbabilityMeasure P] in
private lemma llr_normalize {d : X → ℝ≥0∞} (hm : Measurable d)
    (hz : ∫⁻ x, d x ∂Q ≠ ⊤) (h₀ : ∫⁻ x, d x ∂Q ≠ 0)
    (ha : P ≪ Q) (hd : ∀ᵐ x ∂P, d x = (f x).exp ∧ f x ≠ ⊥) (ht : ∀ x, f x ≠ ⊤) :
    llr (Q.withDensity fun x => d x / ∫⁻ y, d y ∂Q) Q =ᵐ[P]
      fun x => (f x).toReal - Real.log (∫⁻ y, d y ∂Q).toReal := by
  filter_upwards [ha.ae_le (Measure.rnDeriv_withDensity Q
    (hm.div_const (∫⁻ y, d y ∂Q))), hd] with x hx he
  simp only [llr_def]
  rw [hx, he.1, ← EReal.coe_toReal (ht x) he.2, EReal.exp_coe,
    ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_div (Real.exp_pos _).ne' (ENNReal.toReal_pos h₀ hz).ne', Real.log_exp,
    EReal.toReal_coe]

private lemma gibbs_gap (hm : Measurable f) (ht : ∀ x, f x ≠ ⊤)
    (hz : ∫⁻ x, (f x).exp ∂Q ≠ ⊤) (h₀ : ∫⁻ x, (f x).exp ∂Q ≠ 0)
    (hk : klDiv P Q ≠ ⊤) (hf : ∀ᵐ x ∂P, f x ≠ ⊥)
    (hi : Integrable (fun x => (f x).toReal) P) :
    let R := Q.withDensity fun x => (f x).exp / ∫⁻ y, (f y).exp ∂Q
    klDiv P R ≠ ⊤ ∧ (klDiv P R).toReal =
      Real.log (∫⁻ x, (f x).exp ∂Q).toReal - ((∫ x, (f x).toReal ∂P) - (klDiv P Q).toReal) := by
  intro R
  have : IsProbabilityMeasure R := normalize_prob hm.ereal_exp hz h₀
  obtain ⟨ha, hj⟩ := klDiv_ne_top_iff.mp hk
  have hR : P ≪ R := by
    apply Measure.ae_le_iff_absolutelyContinuous.mp
    intro s hs
    have hs' : ∀ᵐ x ∂R, x ∈ s := hs
    unfold R at hs'
    rw [ae_withDensity_iff (hm.ereal_exp.div_const _)] at hs'
    change ∀ᵐ x ∂P, x ∈ s
    filter_upwards [ha.ae_le hs', hf] with x hx hy
    exact hx
      (ENNReal.div_ne_zero.mpr ⟨mt EReal.exp_eq_zero_iff.mp hy, hz⟩)
  have hl := llr_normalize hm.ereal_exp hz h₀ ha (hf.mono fun x hx => ⟨rfl, hx⟩) ht
  have he : llr P R =ᵐ[P] fun x =>
      llr P Q x - ((f x).toReal - Real.log (∫⁻ x, (f x).exp ∂Q).toReal) := by
    filter_upwards [llr_eq_add_of_absolutelyContinuous hR (withDensity_absolutelyContinuous Q _),
      hl] with x hx hx'
    rw [hx, Pi.add_apply, ← hx', add_sub_cancel_right]
  refine ⟨klDiv_ne_top hR ((hj.sub (hi.sub (integrable_const _))).congr he.symm), ?_⟩
  rw [toReal_klDiv_of_measure_eq hR (by simp), integral_congr_ae he,
    integral_sub hj (g := fun x => (f x).toReal - Real.log (∫⁻ x, (f x).exp ∂Q).toReal)
      (hi.sub (integrable_const _)), integral_sub hi (integrable_const _),
    integral_const, probReal_univ, one_smul, toReal_klDiv_of_measure_eq ha (by simp)]
  ring

private lemma gibbs_slice (Q : Measure X) [IsProbabilityMeasure Q] (hm : Measurable f)
    (ht : ∀ x, f x ≠ ⊤) (n : ℕ) :
    ENNReal.log (∫⁻ x, {y | ‖(f y).toReal‖ ≤ (n : ℝ)}.indicator
        (fun y => (f y).exp) x ∂Q) ≤
      ⨆ (P : Measure X) (_ : IsProbabilityMeasure P) (_ : klDiv P Q ≠ ⊤)
        (_ : ∀ᵐ x ∂P, f x ≠ ⊥) (_ : Integrable (fun x => (f x).toReal) P),
        ↑((∫ x, (f x).toReal ∂P) - (klDiv P Q).toReal) := by
  let s := {y | ‖(f y).toReal‖ ≤ (n : ℝ)}
  let d := s.indicator (fun y => (f y).exp)
  have hd : Measurable d := hm.ereal_exp.indicator (measurableSet_le (by fun_prop) measurable_const)
  by_cases h₀ : ∫⁻ x, d x ∂Q = 0
  · rw [ENNReal.log_eq_bot_iff.mpr h₀]
    exact bot_le
  have hz : ∫⁻ x, d x ∂Q ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ : X, EReal.exp ((n : ℝ) : EReal) ∂Q)
      (by simp) (lintegral_mono fun x => ?_)
    by_cases hx : x ∈ s
    · rw [show d x = _ from indicator_of_mem hx _]
      by_cases hb : f x = ⊥
      · simp [hb]
      apply EReal.exp_le_exp_iff.mpr
      rw [← EReal.coe_toReal (ht x) hb]
      exact EReal.coe_le_coe_iff.mpr ((le_abs_self _).trans hx)
    simp [d, hx]
  let P := Q.withDensity fun x => d x / ∫⁻ y, d y ∂Q
  have hP : IsProbabilityMeasure P := normalize_prob hd hz h₀
  have ha : P ≪ Q := withDensity_absolutelyContinuous _ _
  have he : ∀ᵐ x ∂P, x ∈ s ∧ d x = (f x).exp ∧ f x ≠ ⊥ := by
    apply (ae_withDensity_iff (hd.div_const _)).mpr
    refine ae_of_all _ fun x hx => ?_
    have hn := (ENNReal.div_ne_zero.mp hx).1
    have hs : x ∈ s := Classical.byContradiction fun h => hn (indicator_of_notMem h _)
    have hd' : d x = (f x).exp := indicator_of_mem hs _
    exact ⟨hs, hd', fun h => hn (hd'.trans (EReal.exp_eq_zero_iff.mpr h))⟩
  have hi : Integrable (fun x => (f x).toReal) P :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) n (he.mono fun x hx => hx.1)
  have hl := llr_normalize hd hz h₀ ha (he.mono fun x hx => hx.2) ht
  have hk := klDiv_ne_top ha ((hi.sub (integrable_const _)).congr hl.symm)
  refine le_iSup_of_le P (le_iSup_of_le hP (le_iSup_of_le hk
    (le_iSup_of_le (he.mono fun _ ⟨_, _, hx⟩ => hx) (le_iSup_of_le hi ?_))))
  have hlog := ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos h₀ hz)
  rw [ENNReal.ofReal_toReal hz] at hlog
  rw [hlog, EReal.coe_le_coe_iff, toReal_klDiv_of_measure_eq ha (by simp),
    integral_congr_ae hl, integral_sub hi (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_sub_cancel]

omit [IsProbabilityMeasure Q] in
private lemma exp_moment_ne_zero (hm : Measurable f) (ha : P ≪ Q)
    (hf : ∀ᵐ x ∂P, f x ≠ ⊥) : ∫⁻ x, (f x).exp ∂Q ≠ 0 := by
  intro h
  obtain ⟨x, hx, hy⟩ := (hf.and (ha.ae_le ((lintegral_eq_zero_iff hm.ereal_exp).mp h))).exists
  exact hx (EReal.exp_eq_zero_iff.mp hy)

/-- Gibbs variational principle, [PolyanskiyWu2025], CUP prepublication
2024-08-16, Proposition 4.7, p. 74, supremum clause. It suffices to use
finite-divergence laws under which the potential is finite almost everywhere
and integrable. This includes zero and infinite exponential moments on the
left, with the supremum of the empty family equal to negative infinity. -/
theorem log_lintegral_exp_eq_iSup (Q : Measure X) [IsProbabilityMeasure Q]
    (hm : Measurable f) (ht : ∀ x, f x ≠ ⊤) :
    ENNReal.log (∫⁻ x, (f x).exp ∂Q) =
      ⨆ (P : Measure X) (_ : IsProbabilityMeasure P) (_ : klDiv P Q ≠ ⊤)
        (_ : ∀ᵐ x ∂P, f x ≠ ⊥) (_ : Integrable (fun x => (f x).toReal) P),
        ↑((∫ x, (f x).toReal ∂P) - (klDiv P Q).toReal) := by
  apply le_antisymm
  · let d := fun n : ℕ => {y | ‖(f y).toReal‖ ≤ (n : ℝ)}.indicator (fun y => (f y).exp)
    have hd : ∀ n, Measurable (d n) := fun _ =>
      hm.ereal_exp.indicator (measurableSet_le (by fun_prop) measurable_const)
    have hmono : Monotone d := by
      intro i j hij x
      by_cases hx : ‖(f x).toReal‖ ≤ (i : ℝ)
      · simp [d, -Real.norm_eq_abs, hx, hx.trans (Nat.cast_le.mpr hij)]
      simp [d, Set.indicator, -Real.norm_eq_abs, hx]
    have he (x : X) : (f x).exp = ⨆ n, d n x := by
      obtain ⟨n, hn⟩ := exists_nat_ge ‖(f x).toReal‖
      exact le_antisymm (le_iSup_of_le n (by simp [d, -Real.norm_eq_abs, hn]))
        (iSup_le fun i => by simp only [d, Set.indicator]; split <;> simp)
    simp_rw [he]
    rw [lintegral_iSup hd hmono, ← ENNReal.logOrderIso_apply, OrderIso.map_iSup]
    exact iSup_le fun n => gibbs_slice Q hm ht n
  refine iSup_le fun P => iSup_le fun hP => iSup_le fun hk => iSup_le fun hf =>
    iSup_le fun hi => ?_
  by_cases hz : ∫⁻ x, (f x).exp ∂Q = ⊤
  · simp [hz]
  have h₀ := exp_moment_ne_zero hm (klDiv_ne_top_iff.mp hk).1 hf
  have hlog := ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos h₀ hz)
  rw [ENNReal.ofReal_toReal hz] at hlog
  rw [hlog, EReal.coe_le_coe_iff, ← sub_nonneg, ← (gibbs_gap hm ht hz h₀ hk hf hi).2]
  exact ENNReal.toReal_nonneg

/-- Equality in the Gibbs bound of [PolyanskiyWu2025], CUP prepublication
2024-08-16, Proposition 4.7, p. 74, for a finite objective and a
finite exponential moment. The density in (4.13) determines the only possible
optimizer. Its divergence must still be checked for admissibility. -/
theorem gibbs_eq_iff (hm : Measurable f) (ht : ∀ x, f x ≠ ⊤)
    (hz : ∫⁻ x, (f x).exp ∂Q ≠ ⊤)
    (hk : klDiv P Q ≠ ⊤) (hf : ∀ᵐ x ∂P, f x ≠ ⊥)
    (hi : Integrable (fun x => (f x).toReal) P) :
    (∫ x, (f x).toReal ∂P) - (klDiv P Q).toReal =
        Real.log (∫⁻ x, (f x).exp ∂Q).toReal ↔
      P = Q.withDensity fun x => (f x).exp / ∫⁻ y, (f y).exp ∂Q := by
  have h₀ := exp_moment_ne_zero hm (klDiv_ne_top_iff.mp hk).1 hf
  have := normalize_prob hm.ereal_exp hz h₀
  obtain ⟨hne, he⟩ := gibbs_gap hm ht hz h₀ hk hf hi
  rw [eq_comm, ← sub_eq_zero, ← he, ENNReal.toReal_eq_zero_iff,
    or_iff_left hne, klDiv_eq_zero_iff]

omit [IsProbabilityMeasure P] in
private lemma expectation_eq (ht : ∀ x, f x ≠ ⊤) (hf : ∀ᵐ x ∂P, f x ≠ ⊥)
    (hi : Integrable (fun x => (f x).toReal) P) :
    (∫⁻ x, (f x).toENNReal ∂P) ≠ ⊤ ∧
    (↑(∫⁻ x, (f x).toENNReal ∂P) : EReal) - ↑(∫⁻ x, (-f x).toENNReal ∂P) =
      ↑(∫ x, (f x).toReal ∂P) := by
  have hn : (∫⁻ x, (-f x).toENNReal ∂P) = ∫⁻ x, ENNReal.ofReal (-(f x).toReal) ∂P := by
    refine lintegral_congr_ae (hf.mono fun x hx => ?_)
    dsimp only
    rw [← EReal.coe_toReal (ht x) hx, ← EReal.coe_neg, EReal.real_coe_toENNReal,
      EReal.toReal_coe]
  simp_rw [EReal.toENNReal_of_ne_top (ht _)]
  have hp := ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hi.hasFiniteIntegral).ne
  refine ⟨hp, ?_⟩
  rw [hn, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, EReal.coe_sub,
    EReal.coe_ennreal_toReal hp, EReal.coe_ennreal_toReal (x := ∫⁻ x,
      ENNReal.ofReal (-(f x).toReal) ∂P)
      ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hi.neg.hasFiniteIntegral).ne]

private lemma gibbs_le (hm : Measurable f) (ht : ∀ x, f x ≠ ⊤) (hk : klDiv P Q ≠ ⊤)
    (he : (∫⁻ x, (f x).toENNReal ∂P) ≠ ⊤ ∨ (∫⁻ x, (-f x).toENNReal ∂P) ≠ ⊤) :
    (↑(∫⁻ x, (f x).toENNReal ∂P) : EReal) - ↑(∫⁻ x, (-f x).toENNReal ∂P) -
      ↑(klDiv P Q) ≤ ENNReal.log (∫⁻ x, (f x).exp ∂Q) := by
  by_cases hz : ∫⁻ x, (f x).exp ∂Q = ⊤
  · simp [hz]
  by_cases h₀ : ∫⁻ x, (f x).exp ∂Q = 0
  · have ha := (klDiv_ne_top_iff.mp hk).1
    have hb : f =ᵐ[P] fun _ => ⊥ :=
      ha.ae_le (show f =ᵐ[Q] fun _ => ⊥ from
        ((lintegral_eq_zero_iff hm.ereal_exp).mp h₀).mono fun _ hx => EReal.exp_eq_zero_iff.mp hx)
    have hp : (∫⁻ x, (f x).toENNReal ∂P) = ∫⁻ _ : X, (⊥ : EReal).toENNReal ∂P :=
      lintegral_congr_ae (hb.fun_comp EReal.toENNReal)
    have hn : (∫⁻ x, (-f x).toENNReal ∂P) = ∫⁻ _ : X, (-(⊥ : EReal)).toENNReal ∂P :=
      lintegral_congr_ae (hb.fun_comp (fun t => (-t).toENNReal))
    rw [hp, hn]
    simp [sub_eq_add_neg]
  have h : ((↑(∫⁻ x, (f x).toENNReal ∂P) : EReal) - ↑(∫⁻ x, (-f x).toENNReal ∂P) -
      ENNReal.log (∫⁻ x, (f x).exp ∂Q)).toENNReal ≤ klDiv P Q := by
    rw [klDiv_eq_iSup_ereal]
    exact le_iSup_of_le f (le_iSup_of_le hm (le_iSup_of_le ht
      (le_iSup_of_le (pos_of_ne_zero h₀) (le_iSup_of_le hz (le_iSup_of_le he le_rfl)))))
  have hlog := ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos h₀ hz)
  rw [ENNReal.ofReal_toReal hz] at hlog
  rw [hlog, ← EReal.coe_ennreal_toReal hk, EReal.sub_le_iff_le_add
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)), add_comm,
    ← EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
    EReal.coe_ennreal_toReal hk, ← hlog]
  refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)
  rw [EReal.coe_toENNReal_eq_max]
  exact le_max_right _ _

/-- Gibbs variational principle, [PolyanskiyWu2025], CUP prepublication
2024-08-16, Proposition 4.7, p. 74. The supremum includes every law of
finite divergence for which the expectation is defined, allowing either
infinity. The equality criterion in `gibbs_eq_iff` requires the candidate
optimizer to belong to the domain. -/
theorem log_lintegral_exp_eq_iSup_ereal (Q : Measure X) [IsProbabilityMeasure Q]
    (hm : Measurable f) (ht : ∀ x, f x ≠ ⊤) :
    ENNReal.log (∫⁻ x, (f x).exp ∂Q) =
      ⨆ (P : Measure X) (_ : IsProbabilityMeasure P) (_ : klDiv P Q ≠ ⊤)
        (_ : (∫⁻ x, (f x).toENNReal ∂P) ≠ ⊤ ∨ (∫⁻ x, (-f x).toENNReal ∂P) ≠ ⊤),
        (↑(∫⁻ x, (f x).toENNReal ∂P) : EReal) - ↑(∫⁻ x, (-f x).toENNReal ∂P) -
          ↑(klDiv P Q) := by
  refine le_antisymm ?_ (iSup_le fun P => iSup_le fun hP => iSup_le fun hk =>
    iSup_le fun he => gibbs_le hm ht hk he)
  rw [log_lintegral_exp_eq_iSup Q hm ht]
  refine iSup_le fun P => iSup_le fun hP => iSup_le fun hk => iSup_le fun hf =>
    iSup_le fun hi => ?_
  obtain ⟨hp, he⟩ := expectation_eq ht hf hi
  refine le_iSup_of_le P (le_iSup_of_le hP (le_iSup_of_le hk (le_iSup_of_le (Or.inl hp) ?_)))
  rw [he, EReal.coe_sub, EReal.coe_ennreal_toReal hk]

end Cslib.Probability
