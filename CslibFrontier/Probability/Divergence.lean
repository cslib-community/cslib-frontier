/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.FDivergence
public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Probability.ChangeOfMeasure
import CslibFrontier.Probability.Pinsker
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Kullback–Leibler divergence of finite distributions

The library has one divergence notion, Mathlib's `InformationTheory.klDiv`, and one entropy
notion, `Cslib.Probability.PMF.entropy`. This file bridges them. For PMFs on a finite type with
a discrete measurable structure, `klDiv p.toMeasure q.toMeasure` is finite exactly when the
support of `p` is contained in that of `q`, and is then the finite sum
`∑ a, p a * log (p a / q a)` in nats. Consequences:

* Gibbs' inequality: the sum is nonnegative and vanishes only at `p = q`. Equivalently, the
  entropy of `p` is at most its cross-entropy `∑ a, p a * surprisal q a`.
* Entropy is the logarithm of the alphabet size minus the divergence from uniform.
* Mutual information, `H(X) + H(Y) - H(X, Y)`, is the divergence of the joint law from the
  product of its marginals. Entropy is subadditive and conditioning cannot increase it; by the
  equality case of Gibbs' inequality, subadditivity is an equality exactly for independent
  pairs.
* Pinsker's inequality `2 δ(p, q)² ≤ D(p ‖ q)` for the statistical distance `δ`, from the form
  for arbitrary probability measures and events in `Probability/Pinsker`. Statistical distance
  is half of Mathlib's total variation distance `tvDist`.

Divergences are in nats and entropies in bits, so the bridges divide by `log 2`.

## Main results

* `Cslib.Probability.PMF.toReal_klDiv_toMeasure`: the finite-sum formula.
* `Cslib.Probability.PMF.klDiv_toMeasure_ne_top_iff`: finiteness is support inclusion.
* `Cslib.Probability.PMF.klDiv_toMeasure_eq_efDiv`: identification with `efDiv klFun ⊤`.
* `Cslib.Probability.PMF.klDiv_toMeasure_bind_le`,
  `Cslib.Probability.PMF.klDiv_toMeasure_map_le`: data processing under Markov kernels and
  deterministic maps.
* `Cslib.Probability.PMF.sum_mul_log_div_nonneg`, `.sum_mul_log_div_eq_zero_iff`: Gibbs.
* `Cslib.Probability.PMF.entropy_le_sum_mul_surprisal`: entropy is at most cross-entropy.
* `Cslib.Probability.PMF.entropy_le_logb_card_of_support_subset`: entropy is at most the
  logarithm of the support size.
* `Cslib.Probability.PMF.entropy_eq_logb_card_sub_klDiv`: entropy and divergence from uniform.
* `Cslib.Probability.PMF.entropy_map_fst_add_entropy_map_snd_sub_entropy`: mutual information.
* `Cslib.Probability.PMF.entropy_le_entropy_map_fst_add_entropy_map_snd`: subadditivity, with
  equality exactly for independent pairs
  (`Cslib.Probability.PMF.entropy_eq_entropy_map_fst_add_entropy_map_snd_iff`).
* `Cslib.Probability.PMF.conditionalEntropy_le_entropy_map_snd`: conditioning reduces entropy.
* `Cslib.Probability.PMF.ofReal_two_mul_dist_sq_le_klDiv`,
  `Cslib.Probability.PMF.dist_le_sqrt_toReal_klDiv_div_two`: Pinsker's inequality.
* `Cslib.Probability.PMF.kl_change_of_measure_lower`: KL change-of-measure lower bound on an
  event holding mass at least `c > 0` under `Q`.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006],
  Theorems 2.6.3 (Gibbs), 2.6.4 (uniform maximizes entropy), 2.6.5 (conditioning reduces
  entropy), 2.6.6 (independence bound on entropy, here for two variables), Section 2.3 and
  Theorem 2.4.1 (mutual information) and Lemma 11.6.1 (Pinsker).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory

variable {α β : Type*}

namespace PMF

/-! ### The finite-sum formula -/

section Bridge

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- A PMF measure on a countable type is absolutely continuous with respect to another exactly
when its support is contained in the other's support. -/
theorem toMeasure_absolutelyContinuous_iff [Countable α] {p q : PMF α} :
    p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
  refine ⟨fun h a ha => by_contra fun hq => ha ?_, fun h s hs => ?_⟩
  · simpa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)] using
      h ((PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)).trans
        ((PMF.apply_eq_zero_iff q a).mpr hq))
  · rw [PMF.toMeasure_apply_eq_zero_iff _ (Set.to_countable s).measurableSet] at hs ⊢
    exact hs.mono_left h

/-- The finite-sum formula for the Kullback–Leibler divergence of finite distributions, in
nats. Null outcomes of `p` contribute zero. -/
theorem toReal_klDiv_toMeasure [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    (klDiv p.toMeasure q.toMeasure).toReal =
      ∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  have hac := toMeasure_absolutelyContinuous_iff.mpr h
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  have hdensity : p.toMeasure = q.toMeasure.withDensity (fun a => p a / q a) :=
    Measure.ext_of_singleton fun a => by
      rw [withDensity_apply _ (measurableSet_singleton a), lintegral_singleton,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
      by_cases hq : q a = 0
      · simp [by_contra fun hp => h hp hq, hq]
      · exact (ENNReal.div_mul_cancel hq (PMF.apply_ne_top q a)).symm
  have hrn : p.toMeasure.rnDeriv q.toMeasure =ᵐ[p.toMeasure] fun a => p a / q a :=
    hac.ae_le (hdensity ▸ Measure.rnDeriv_withDensity q.toMeasure (measurable_of_countable _))
  rw [integral_congr_ae (hrn.mono fun a ha => by rw [llr, ha]), PMF.integral_eq_sum]
  simp [ENNReal.toReal_div]

/-- The divergence of finite distributions is finite exactly when the support of the first is
contained in the support of the second. -/
theorem klDiv_toMeasure_ne_top_iff [Finite α] {p q : PMF α} :
    klDiv p.toMeasure q.toMeasure ≠ ⊤ ↔ p.support ⊆ q.support :=
  ⟨fun h => toMeasure_absolutelyContinuous_iff.mp (klDiv_ne_top_iff.mp h).1,
    fun h => klDiv_ne_top (toMeasure_absolutelyContinuous_iff.mpr h) Integrable.of_finite⟩

/-- The divergence of finite distributions with nested supports, as an extended real. -/
theorem klDiv_toMeasure_eq_ofReal [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    klDiv p.toMeasure q.toMeasure =
      ENNReal.ofReal (∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) := by
  rw [← toReal_klDiv_toMeasure h, ENNReal.ofReal_toReal (klDiv_toMeasure_ne_top_iff.mpr h)]

/-- Identification of Kullback–Leibler divergence on finite discrete distributions with the
Csiszár `f`-divergence for `InformationTheory.klFun` and recession slope `⊤`. -/
theorem klDiv_toMeasure_eq_efDiv [Finite α] (p q : PMF α) :
    klDiv p.toMeasure q.toMeasure = efDiv InformationTheory.klFun ⊤ p q := by
  let := Fintype.ofFinite α
  by_cases h : p.support ⊆ q.support
  · rw [klDiv_toMeasure_eq_ofReal h, efDiv_eq_tsum, tsum_fintype]
    have hsum_eq :
        ∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) =
          ∑ a, (q a).toReal * InformationTheory.klFun ((p a).toReal / (q a).toReal) := by
      have hterm (a : α) :
          (q a).toReal * InformationTheory.klFun ((p a).toReal / (q a).toReal) =
            (p a).toReal * Real.log ((p a).toReal / (q a).toReal) +
              (q a).toReal - (p a).toReal := by
        by_cases hqa : q a = 0
        · have hpa : p a = 0 :=
            (PMF.apply_eq_zero_iff p a).mpr fun hap => (PMF.apply_eq_zero_iff q a).mp hqa (h hap)
          simp [hqa, hpa]
        · have hqpos : 0 < (q a).toReal := ENNReal.toReal_pos hqa (q.apply_ne_top a)
          rw [InformationTheory.klFun_apply]
          field_simp [hqpos.ne']
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_toReal,
        add_sub_cancel_right]
    rw [hsum_eq, ENNReal.ofReal_sum_of_nonneg fun a _ =>
      mul_nonneg ENNReal.toReal_nonneg (InformationTheory.klFun_nonneg
        (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases eq_or_ne (q a) 0 with hqa | hqa
    · have hpa : p a = 0 :=
        (PMF.apply_eq_zero_iff p a).mpr fun hap => (PMF.apply_eq_zero_iff q a).mp hqa (h hap)
      simp [hqa, hpa]
    · rw [efDivTerm_of_ne_zero _ _ hqa, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (q.apply_ne_top a)]
  · have hkl : klDiv p.toMeasure q.toMeasure = ⊤ := by
      by_contra hne
      exact h (klDiv_toMeasure_ne_top_iff.mp hne)
    rw [hkl, eq_comm, efDiv_eq_tsum, tsum_fintype, ENNReal.sum_eq_top]
    obtain ⟨a, hap, haq⟩ := Set.not_subset.mp h
    have hqa : q a = 0 := (PMF.apply_eq_zero_iff q a).mpr haq
    have hpa : p a ≠ 0 := (PMF.mem_support_iff p a).mp hap
    exact ⟨a, Finset.mem_univ _, by rw [hqa, efDivTerm_zero_right, ENNReal.top_mul hpa]⟩

/-- **Data processing** for Kullback–Leibler divergence under a Markov kernel on a countable
domain `α`, derived from Mathlib's `InformationTheory.klDiv_comp_right_le`. -/
theorem klDiv_toMeasure_bind_le [Countable α] [MeasurableSpace β]
    (p q : PMF α) (K : α → PMF β) :
    klDiv (p.bind K).toMeasure (q.bind K).toMeasure ≤ klDiv p.toMeasure q.toMeasure := by
  let κ : Kernel α β := ⟨fun a => (K a).toMeasure, measurable_of_countable _⟩
  have : IsMarkovKernel κ := ⟨fun a => show IsProbabilityMeasure (K a).toMeasure from inferInstance⟩
  have hbind (r : PMF α) : κ ∘ₘ r.toMeasure = (r.bind K).toMeasure := by
    ext s hs
    rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ hs,
      _root_.PMF.toMeasure_bind_apply r K s hs]
    refine tsum_congr fun a => ?_
    simp [κ, _root_.PMF.toMeasure_apply_singleton r a (measurableSet_singleton a)]
  rw [← hbind p, ← hbind q]
  exact klDiv_comp_right_le p.toMeasure q.toMeasure κ

/-- **Data processing**: a deterministic map cannot increase the divergence of distributions on
a countable type. -/
theorem klDiv_toMeasure_map_le [Countable α] [MeasurableSpace β] (p q : PMF α) (f : α → β) :
    klDiv (p.map f).toMeasure (q.map f).toMeasure ≤ klDiv p.toMeasure q.toMeasure := by
  have hf : Measurable f := measurable_of_countable f
  rw [← _root_.PMF.toMeasure_map f p hf, ← _root_.PMF.toMeasure_map f q hf]
  exact klDiv_map_le _ _ hf

end Bridge

/-! ### Gibbs' inequality -/

section Gibbs

variable [Fintype α]

/-- **Gibbs' inequality**: the divergence sum of finite distributions is nonnegative. -/
theorem sum_mul_log_div_nonneg {p q : PMF α} (h : p.support ⊆ q.support) :
    0 ≤ ∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  let : MeasurableSpace α := ⊤
  rw [← toReal_klDiv_toMeasure h]
  exact ENNReal.toReal_nonneg

/-- The equality case of Gibbs' inequality: the divergence sum vanishes only for equal
distributions. -/
theorem sum_mul_log_div_eq_zero_iff {p q : PMF α} (h : p.support ⊆ q.support) :
    ∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) = 0 ↔ p = q := by
  let : MeasurableSpace α := ⊤
  rw [← toReal_klDiv_toMeasure h, ENNReal.toReal_eq_zero_iff,
    or_iff_left (klDiv_toMeasure_ne_top_iff.mpr h), klDiv_eq_zero_iff]
  exact PMF.toMeasure_injective.eq_iff

omit [Fintype α] in
/-- Where `p` has positive mass, the information-content gap of `p` and `q` is the logarithm
of their mass ratio, in bits. -/
private theorem mul_surprisal_sub_eq {p q : PMF α} (h : p.support ⊆ q.support) (a : α) :
    (p a).toReal * (surprisal q a - surprisal p a) =
      (p a).toReal * Real.log ((p a).toReal / (q a).toReal) / Real.log 2 := by
  by_cases hp : p a = 0
  · simp [hp]
  have hq : q a ≠ 0 := (PMF.mem_support_iff q a).mp (h ((PMF.mem_support_iff p a).mpr hp))
  have hp' : (p a).toReal ≠ 0 := by ennreal_to_real using hp
  have hq' : (q a).toReal ≠ 0 := by ennreal_to_real using hq
  rw [surprisal, surprisal, Real.logb, Real.logb, Real.log_div hp' hq']
  ring

/-- **Gibbs' inequality** in entropy form: the entropy of `p` is at most its cross-entropy
relative to any `q` whose support contains that of `p`. -/
theorem entropy_le_sum_mul_surprisal {p q : PMF α} (h : p.support ⊆ q.support) :
    entropy p ≤ ∑ a, (p a).toReal * surprisal q a := by
  rw [entropy_eq_sum_surprisal, ← sub_nonneg, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, mul_surprisal_sub_eq h, ← Finset.sum_div]
  exact div_nonneg (sum_mul_log_div_nonneg h) (Real.log_nonneg (by norm_num))

omit [Fintype α] in
/-- The uniform distribution on a nonempty finite set has the logarithm of its size as
entropy. -/
theorem entropy_uniformOfFinset [Finite α] (s : Finset α) (hs : s.Nonempty) :
    entropy (uniformOfFinset s hs) = Real.logb 2 s.card := by
  classical
  let := Fintype.ofFinite α
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hterm (a : α) : Real.negMulLog ((uniformOfFinset s hs) a).toReal =
      if a ∈ s then (s.card : ℝ)⁻¹ * Real.log s.card else 0 := by
    by_cases ha : a ∈ s <;> simp [ha, Real.negMulLog, Real.log_inv]
  rw [entropy_eq_sum]
  simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    Real.logb]
  field_simp

omit [Fintype α] in
/-- A distribution supported on a finite set `s` has entropy at most `log₂ |s|`. This is Gibbs'
inequality against the uniform distribution on `s`. -/
theorem entropy_le_logb_card_of_support_subset [Finite α] (p : PMF α) {s : Finset α}
    (h : p.support ⊆ s) : entropy p ≤ Real.logb 2 s.card := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hs : s.Nonempty := ⟨a, h ha⟩
  refine (entropy_le_sum_mul_surprisal (q := uniformOfFinset s hs)
    fun b hb => (mem_support_uniformOfFinset_iff hs b).mpr (h hb)).trans_eq ?_
  have hterm (b : α) : (p b).toReal * surprisal (uniformOfFinset s hs) b =
      (p b).toReal * Real.logb 2 s.card := by
    by_cases hb : p b = 0
    · simp [hb]
    · simp [surprisal, Finset.mem_coe.mp (h hb), Real.logb_inv]
  simp only [hterm, ← Finset.sum_mul, sum_toReal, one_mul]

/-- Entropy is the logarithm of the alphabet size minus the divergence from the uniform
distribution, converted to bits. -/
theorem entropy_eq_logb_card_sub_klDiv [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) :
    entropy p = Real.logb 2 (Fintype.card α) -
      (klDiv p.toMeasure (PMF.uniformOfFintype α).toMeasure).toReal / Real.log 2 := by
  rw [toReal_klDiv_toMeasure fun _ _ => by simp [PMF.mem_support_iff], entropy_eq_sum_surprisal]
  have hcard : (0 : ℝ) < Fintype.card α := mod_cast Fintype.card_pos
  have hterm (a : α) : (p a).toReal * Real.log ((p a).toReal /
      ((PMF.uniformOfFintype α) a).toReal) / Real.log 2 =
        (p a).toReal * Real.logb 2 (Fintype.card α) - (p a).toReal * surprisal p a := by
    by_cases hp : p a = 0
    · simp [hp]
    have hp' : (p a).toReal ≠ 0 := by ennreal_to_real using hp
    simp only [PMF.uniformOfFintype_apply]
    ennreal_to_real
    simp only [div_inv_eq_mul, surprisal, Real.logb, Real.log_mul hp' hcard.ne']
    ring
  simp only [Finset.sum_div, hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal,
    one_mul]
  ring

end Gibbs

/-! ### Mutual information and subadditivity -/

section MutualInformation

/-- A joint law is supported where the product of its marginals is. -/
theorem support_subset_bind_map_prodMk (joint : PMF (α × β)) :
    joint.support ⊆
      ((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·)).support := by
  intro pair hpair
  rw [PMF.mem_support_iff, bind_map_prodMk_apply]
  exact mul_ne_zero
    (ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hpair) (le_map_apply joint _ pair)))
    (ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hpair) (le_map_apply joint _ pair)))

/-- **Mutual information** `I(X; Y) = H(X) + H(Y) - H(X, Y)`, in bits, is the divergence of
the joint law from the product of its marginals. -/
theorem entropy_map_fst_add_entropy_map_snd_sub_entropy [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (joint : PMF (α × β)) :
    entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint =
      (klDiv joint.toMeasure
        ((joint.map Prod.fst).toMeasure.prod (joint.map Prod.snd).toMeasure)).toReal /
          Real.log 2 := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [← toMeasure_bind_pair, toReal_klDiv_toMeasure (support_subset_bind_map_prodMk joint)]
  have hterm (pair : α × β) : (joint pair).toReal * Real.log ((joint pair).toReal /
      (((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·)) pair).toReal) =
        -Real.negMulLog (joint pair).toReal -
          (joint pair).toReal * Real.log ((joint.map Prod.fst) pair.1).toReal -
            (joint pair).toReal * Real.log ((joint.map Prod.snd) pair.2).toReal := by
    by_cases hp : joint pair = 0
    · simp [hp]
    have hp' : (joint pair).toReal ≠ 0 := by ennreal_to_real using hp
    have h1 : ((joint.map Prod.fst) pair.1).toReal ≠ 0 := by
      ennreal_to_real using
        ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hp) (le_map_apply joint Prod.fst pair))
    have h2 : ((joint.map Prod.snd) pair.2).toReal ≠ 0 := by
      ennreal_to_real using
        ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hp) (le_map_apply joint Prod.snd pair))
    rw [bind_map_prodMk_apply]
    ennreal_to_real
    rw [Real.log_div hp' (mul_ne_zero h1 h2), Real.log_mul h1 h2, Real.negMulLog]
    ring
  simp only [hterm, Finset.sum_sub_distrib]
  rw [← sum_map_mul joint Prod.fst (fun a => Real.log ((joint.map Prod.fst) a).toReal),
    ← sum_map_mul joint Prod.snd (fun b => Real.log ((joint.map Prod.snd) b).toReal)]
  simp only [entropy_eq_sum, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

variable [Finite α] [Finite β]

/-- **Conditioning reduces entropy**: the entropy of the second component given the first is
at most its unconditional entropy. -/
theorem conditionalEntropy_le_entropy_map_snd (joint : PMF (α × β)) :
    conditionalEntropy joint ≤ entropy (joint.map Prod.snd) := by
  have hm : joint.map (fun pair => ((), pair.2)) = (joint.map Prod.snd).map ((), ·) := by
    rw [PMF.map_comp]; rfl
  simpa only [hm, conditionalEntropy_map_const] using
    conditionalEntropy_map_fst_ge joint (fun _ => ())

/-- **Subadditivity of entropy**: the joint entropy is at most the sum of the marginal
entropies ([CoverThomas2006], Theorem 2.6.6 for two variables). -/
theorem entropy_le_entropy_map_fst_add_entropy_map_snd (joint : PMF (α × β)) :
    entropy joint ≤ entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) := by
  have h := conditionalEntropy_le_entropy_map_snd joint
  rw [conditionalEntropy] at h; linarith

/-- Subadditivity of entropy is an equality exactly for independent pairs, whose joint law is
the product of its marginals. -/
theorem entropy_eq_entropy_map_fst_add_entropy_map_snd_iff (joint : PMF (α × β)) :
    entropy joint = entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) ↔
      joint = (joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  have h := entropy_map_fst_add_entropy_map_snd_sub_entropy joint
  rw [← toMeasure_bind_pair] at h
  rw [eq_comm, ← sub_eq_zero, h, div_eq_zero_iff,
    or_iff_left (Real.log_pos (by norm_num)).ne', ENNReal.toReal_eq_zero_iff,
    or_iff_left (klDiv_toMeasure_ne_top_iff.mpr (support_subset_bind_map_prodMk joint)),
    klDiv_eq_zero_iff]
  exact PMF.toMeasure_injective.eq_iff

end MutualInformation

/-! ### Pinsker's inequality -/

section Pinsker

variable [Fintype α]

/-- **Pinsker's inequality** for finite distributions: twice the squared statistical distance
is at most the Kullback–Leibler divergence, in nats. -/
theorem ofReal_two_mul_dist_sq_le_klDiv [MeasurableSpace α] [MeasurableSingletonClass α]
    (p q : PMF α) : ENNReal.ofReal (2 * dist p q ^ 2) ≤ klDiv p.toMeasure q.toMeasure := by
  have hsq : 2 * (tvDist p.toMeasure q.toMeasure / 2) ^ 2 =
      tvDist p.toMeasure q.toMeasure ^ 2 / 2 := by ring
  rw [dist_eq_tvDist_toMeasure_div_two, hsq]
  exact ofReal_tvDist_sq_div_two_le_klDiv p.toMeasure q.toMeasure

/-- **Pinsker's inequality** with a finite-sum divergence. -/
theorem two_mul_dist_sq_le_sum_mul_log_div {p q : PMF α} (h : p.support ⊆ q.support) :
    2 * dist p q ^ 2 ≤ ∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  let : MeasurableSpace α := ⊤
  exact (ENNReal.ofReal_le_ofReal_iff (sum_mul_log_div_nonneg h)).mp
    (klDiv_toMeasure_eq_ofReal h ▸ ofReal_two_mul_dist_sq_le_klDiv p q)

/-- **Pinsker's inequality** in its usual form: statistical distance is at most
`sqrt (D(p ‖ q) / 2)`, the divergence in nats. -/
theorem dist_le_sqrt_toReal_klDiv_div_two [MeasurableSpace α] [MeasurableSingletonClass α]
    {p q : PMF α} (h : p.support ⊆ q.support) :
    dist p q ≤ Real.sqrt ((klDiv p.toMeasure q.toMeasure).toReal / 2) := by
  rw [toReal_klDiv_toMeasure h]
  exact Real.le_sqrt_of_sq_le (by linarith [two_mul_dist_sq_le_sum_mul_log_div h])

end Pinsker

/-! ### Change of measure -/

section ChangeOfMeasure

/-- Change-of-measure lower bound for finite distributions: if `Q.support ⊆ P.support` and
`Q(E) ≥ c` with `0 < c`, then `P(E) ≥ exp (-(KL(Q ‖ P) + log 2) / c)`. -/
theorem kl_change_of_measure_lower [Fintype α] (Q P : PMF α)
    (hsupp : Q.support ⊆ P.support) (E : Finset α) {c : ℝ} (hc : 0 < c)
    (hQE : c ≤ ∑ a ∈ E, (Q a).toReal) :
    Real.exp (-(∑ a, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal) + Real.log 2) / c) ≤
      ∑ a ∈ E, (P a).toReal := by
  classical
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  set KL := ∑ a, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal)
  set qE := ∑ a ∈ E, (Q a).toReal
  set pE := ∑ a ∈ E, (P a).toReal
  have hpE_le : pE ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg (f := fun a => (P a).toReal)
      fun _ => ENNReal.toReal_nonneg).trans_eq (sum_toReal P)
  have hpE_pos : 0 < pE := by
    by_contra! h0
    have hp0 : ∀ a ∈ E, (P a).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => ENNReal.toReal_nonneg).mp
        (le_antisymm h0 (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
    have hq0 : qE = 0 := Finset.sum_eq_zero fun a ha => by
      have haP : P a = 0 := ((ENNReal.toReal_eq_zero_iff _).mp (hp0 a ha)).resolve_right
        (P.apply_ne_top a)
      have haQ : Q a = 0 := by_contra fun hne =>
        (PMF.apply_eq_zero_iff P a).mp haP (hsupp ((PMF.mem_support_iff Q a).mpr hne))
      simp only [haQ, ENNReal.toReal_zero]
    linarith
  let f : α → ℝ := fun a => if a ∈ E then -Real.log pE else 0
  have hcm := integral_le_toReal_klDiv_add_log_integral_exp
    (klDiv_toMeasure_ne_top_iff.mpr hsupp) (Integrable.of_finite (μ := Q.toMeasure) (f := f))
    (Integrable.of_finite (μ := P.toMeasure))
  rw [toReal_klDiv_toMeasure hsupp, PMF.integral_eq_sum, PMF.integral_eq_sum] at hcm
  have hfQ : (∑ a, (Q a).toReal • f a) = qE * (-Real.log pE) := by
    simp only [smul_eq_mul, f, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.sum_mul, qE]
  have hfP : (∑ a, (P a).toReal • Real.exp (f a)) = 2 - pE := by
    have hpt (a : α) : (P a).toReal • Real.exp (f a) =
        (P a).toReal + if a ∈ E then (P a).toReal * (pE⁻¹ - 1) else 0 := by
      by_cases ha : a ∈ E
      · simp only [smul_eq_mul, f, ha, ↓reduceIte, Real.exp_neg, Real.exp_log hpE_pos]
        ring
      · simp only [smul_eq_mul, f, ha, ↓reduceIte, Real.exp_zero, mul_one, add_zero]
    simp_rw [hpt, Finset.sum_add_distrib, sum_toReal, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.sum_mul]
    change 1 + pE * (pE⁻¹ - 1) = 2 - pE
    rw [mul_sub, mul_one, mul_inv_cancel₀ hpE_pos.ne']
    ring
  rw [hfQ, hfP] at hcm
  have hlog2 : Real.log (2 - pE) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
  have hc_le : c * (-Real.log pE) ≤ KL + Real.log 2 :=
    (mul_le_mul_of_nonneg_right hQE (neg_nonneg.mpr (Real.log_nonpos hpE_pos.le hpE_le))).trans
      (by linarith)
  have hlog_lb : -(KL + Real.log 2) / c ≤ Real.log pE := by
    rw [div_le_iff₀ hc]
    linarith
  exact (Real.exp_le_exp.mpr hlog_lb).trans_eq (Real.exp_log hpE_pos)

end ChangeOfMeasure

end PMF

end Cslib.Probability
