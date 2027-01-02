/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Entropy.CrossEntropy
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Maximum entropy under a mean energy constraint

The Gibbs cross-entropy is affine in the mean energy. On a countably infinite
alphabet an interior budget selects a Gibbs law by minimizing the partition
sum of the centered energy. The attainment proofs for all feasible budgets,
including the minimum energy boundary, are original extensions of Example 5.2.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Example 5.2, p. 100.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal
open MeasureTheory ProbabilityTheory Filter Topology

variable {α : Type*}

private lemma crossEntropy_gibbs (p q : PMF α) (f : α → ℝ) {t m Z : ℝ}
    (hm : HasSum (fun x => (p x).toReal * f x) m) (hZ : 0 < Z)
    (hq : ∀ y, (q y).toReal = Real.exp (-t * f y) / Z) :
    crossEntropy p q * ENNReal.ofReal (Real.log 2) = ENNReal.ofReal (t * m + Real.log Z) := by
  have hs : p.support ⊆ q.support := by
    intro y _ hy
    have h : 0 < (q y).toReal := (hq y).symm ▸ div_pos (Real.exp_pos _) hZ
    simp [hy] at h
  have hl := Real.log_pos one_lt_two
  have hsum : HasSum (fun y => (p y).toReal * surprisal q y)
      ((t * m + Real.log Z) / Real.log 2) := by
    have h := ((hm.mul_left t).add
      ((summable_toReal p).hasSum.mul_right (Real.log Z))).div_const (Real.log 2)
    rw [tsum_toReal, one_mul] at h
    refine h.congr_fun fun y => ?_
    rw [surprisal, Real.logb, hq, Real.log_div (Real.exp_pos _).ne' hZ.ne']
    rw [Real.log_exp]
    ring
  rw [crossEntropy_eq_of_hasSum hs hsum, ← ENNReal.ofReal_mul' hl.le, div_mul_cancel₀ _ hl.ne']

private lemma exists_gibbs [Nonempty α] (f : α → ℝ) {t : ℝ}
    (hz : Summable fun x => Real.exp (-t * f x)) :
    0 < ∑' x, Real.exp (-t * f x) ∧
    ∃ q : PMF α, ∀ x, (q x).toReal = Real.exp (-t * f x) / ∑' y, Real.exp (-t * f y) := by
  let w := fun x => Real.exp (-t * f x)
  let Z := ∑' x, w x
  obtain ⟨x⟩ := ‹Nonempty α›
  have hZ : 0 < Z := hz.tsum_pos (fun _ => (Real.exp_pos _).le) x (Real.exp_pos _)
  have he : (∑' x, ENNReal.ofReal (w x)) = ENNReal.ofReal Z :=
    (ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hz).symm
  let q := PMF.normalize (fun x => ENNReal.ofReal (w x))
    (he.trans_ne (ENNReal.ofReal_pos.mpr hZ).ne') (he.trans_ne ENNReal.ofReal_ne_top)
  have hq (y : α) : (q y).toReal = w y / Z := by
    rw [PMF.normalize_apply, he, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal hZ.le, div_eq_mul_inv]
  exact ⟨hZ, q, hq⟩

/-- The Gibbs bound for discrete entropy (Example 5.2). The mean energy is
at most `a` and the partition sum converges at every positive inverse
temperature. Entropy on the left is converted from bits to nats. -/
theorem extendedEntropy_le_iInf_log_partition (p : PMF α) (f : α → ℝ) {m a : ℝ}
    (hm : HasSum (fun x => (p x).toReal * f x) m) (ha : m ≤ a)
    (hz : ∀ t : ℝ, 0 < t → Summable fun x => Real.exp (-t * f x)) :
    extendedEntropy p * ENNReal.ofReal (Real.log 2) ≤
      ⨅ t : ℝ, ⨅ _ : 0 < t, ENNReal.ofReal (t * a + Real.log (∑' x, Real.exp (-t * f x))) := by
  refine le_iInf fun t => le_iInf fun ht => ?_
  have : Nonempty α := p.support_nonempty.to_subtype.map Subtype.val
  obtain ⟨hZ, q, hq⟩ := exists_gibbs f (hz t ht)
  apply le_trans (mul_le_mul_of_nonneg_right (extendedEntropy_le_crossEntropy p q) zero_le)
  rw [crossEntropy_gibbs p q f hm hZ hq]
  exact ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left ha ht.le) le_rfl)

/-- The Gibbs bound in Example 5.2 is attained when a positive inverse temperature
gives a Gibbs law whose mean energy saturates the constraint. This proves optimality
of that temperature without requiring a minimizer of the dual objective as input. -/
theorem extendedEntropy_eq_iInf_log_partition_of_gibbs (p : PMF α) (f : α → ℝ) {a t : ℝ}
    (ha : HasSum (fun x => (p x).toReal * f x) a)
    (hz : ∀ s : ℝ, 0 < s → Summable fun x => Real.exp (-s * f x)) (ht : 0 < t)
    (hp : ∀ x, (p x).toReal = Real.exp (-t * f x) / ∑' y, Real.exp (-t * f y)) :
    extendedEntropy p * ENNReal.ofReal (Real.log 2) =
      ⨅ s : ℝ, ⨅ _ : 0 < s, ENNReal.ofReal (s * a + Real.log (∑' x, Real.exp (-s * f x))) := by
  refine le_antisymm (extendedEntropy_le_iInf_log_partition p f ha le_rfl hz) ?_
  obtain ⟨x, _⟩ := p.support_nonempty
  have hZ := (hz t ht).tsum_pos (fun _ => (Real.exp_pos _).le) x (Real.exp_pos _)
  rw [← crossEntropy_self p, crossEntropy_gibbs p p f ha hZ hp]
  exact iInf_le_of_le t (iInf_le _ ht)

private lemma exists_zero_weighted_sum [Infinite α] (g : α → ℝ)
    (hg : ∃ x, 0 < g x) (hs : ∀ t : ℝ, 0 < t → Summable fun x => Real.exp (t * g x)) :
    ∃ t : ℝ, 0 < t ∧ HasSum (fun x => g x * Real.exp (t * g x)) 0 := by
  have : Countable α := Set.countable_univ_iff.mp (by
    simpa [Function.support, Real.exp_ne_zero] using (hs 1 one_pos).countable_support)
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  let F := mgf g Measure.count
  have hi (t : ℝ) (ht : 0 < t) : t ∈ interior (integrableExpSet g Measure.count) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (lt_mem_nhds ht)
    exact fun s h => integrable_count_iff.mpr (hs s h).norm
  have he (t : ℝ) (ht : 0 < t) : F t = ∑' x, Real.exp (t * g x) := by
    have h := integrable_of_mem_integrableExpSet (interior_subset (hi t ht))
    simpa [F, mgf, measureReal_def] using integral_countable h
  obtain ⟨n, hn⟩ := exists_nat_gt (F 1)
  obtain ⟨s, hs'⟩ := Infinite.exists_subset_card_eq α n
  have h0 : F 1 < ∑ x ∈ s, Real.exp (0 * g x) := by simpa [hs'] using hn
  have hc : Continuous (fun t : ℝ => ∑ x ∈ s, Real.exp (t * g x)) := by fun_prop
  obtain ⟨l, ⟨hl, hl1⟩, hsl⟩ :=
    (((show ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l from eventually_mem_nhdsWithin).and
      ((gt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds)).and
      (hc.continuousAt.continuousWithinAt.eventually (lt_mem_nhds h0))).exists
  have hfl : F 1 < F l := by
    rw [he l hl]
    exact hsl.trans_le ((hs l hl).sum_le_tsum s fun _ _ => (Real.exp_pos _).le)
  obtain ⟨x, hx⟩ := hg
  obtain ⟨r, hr⟩ := exists_gt (max (1 : ℝ) (F 1 / g x))
  obtain ⟨hr1, hrx⟩ := max_lt_iff.mp hr
  have hr0 := zero_lt_one.trans hr1
  have hfr : F 1 < F r := by
    rw [he r hr0]
    refine lt_of_lt_of_le ?_ ((hs r hr0).le_tsum x fun _ _ => (Real.exp_pos _).le)
    exact ((div_lt_iff₀ hx).mp hrx).trans_le
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hcont : ContinuousOn F (Set.Icc l r) :=
    continuousOn_mgf.mono fun t ht => hi t (hl.trans_le ht.1)
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isLocalMin_mem_open Set.Ioo_subset_Icc_self
    hcont (show (1 : ℝ) ∈ Set.Icc l r from ⟨hl1.le, hr1.le⟩) (by
      rintro y ⟨⟨h1, h2⟩, h3⟩
      rcases h1.eq_or_lt with rfl | h
      · exact hfl
      exact h2.eq_or_lt.elim (fun hy => hy.symm ▸ hfr) (fun h' => (h3 ⟨h, h'⟩).elim))
    isOpen_Ioo
  have ht0 := hl.trans ht.1
  have hz := hmin.hasDerivAt_eq_zero (hasDerivAt_mgf (hi t ht0))
  have hi' : Integrable (fun x => g x * Real.exp (t * g x)) Measure.count := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet (hi t ht0) 1
  refine ⟨t, ht0, ?_⟩
  rw [← hz, integral_countable hi']
  simpa [measureReal_def] using (integrable_count_iff.mp hi').of_norm.hasSum

private lemma exp_mul_sub (a t b : ℝ) :
    Real.exp (t * (a - b)) = Real.exp (t * a) * Real.exp (-t * b) := by
  rw [← Real.exp_add]
  ring_nf

/-- For an infinite alphabet and an energy budget strictly above some
energy level, the Gibbs law of Example 5.2 exists and attains the bound. The
partition sum is finite at every positive inverse temperature, forcing countability. -/
theorem exists_gibbs_entropy_maximizer [Infinite α] (f : α → ℝ) {a : ℝ}
    (ha : ∃ x, f x < a)
    (hz : ∀ s : ℝ, 0 < s → Summable fun x => Real.exp (-s * f x)) :
    ∃ t : ℝ, 0 < t ∧ ∃ p : PMF α,
      (∀ x, (p x).toReal = Real.exp (-t * f x) / ∑' y, Real.exp (-t * f y)) ∧
      HasSum (fun x => (p x).toReal * f x) a ∧
      extendedEntropy p * ENNReal.ofReal (Real.log 2) =
        ⨅ s : ℝ, ⨅ _ : 0 < s, ENNReal.ofReal (s * a + Real.log (∑' x, Real.exp (-s * f x))) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨t, ht, h⟩ := exists_zero_weighted_sum (fun y => a - f y)
    ⟨x, sub_pos.mpr hx⟩ (fun t ht => by
      simp only [exp_mul_sub]
      exact (hz t ht).mul_left _)
  obtain ⟨_, p, hp⟩ := exists_gibbs f (hz t ht)
  let Z := ∑' y, Real.exp (-t * f y)
  have hm : HasSum (fun x => (p x).toReal * f x) a := by
    have hsum := (((summable_toReal p).hasSum.mul_right a).sub
      ((h.div_const (Real.exp (t * a))).div_const Z))
    rw [tsum_toReal, one_mul, zero_div, zero_div, sub_zero] at hsum
    refine hsum.congr_fun fun y => ?_
    rw [exp_mul_sub, ← mul_assoc, mul_right_comm, mul_div_cancel_right₀ _ (Real.exp_pos _).ne', hp]
    unfold Z
    ring
  exact ⟨t, ht, p, hp, hm, extendedEntropy_eq_iInf_log_partition_of_gibbs p f hm hz ht hp⟩

/-- Exact attainment of the discrete entropy bound for a feasible budget on an
infinite alphabet. At minimum energy, the uniform law on the ground
states is optimal, even though no finite inverse temperature need work. -/
theorem exists_extendedEntropy_eq_iInf_log_partition [Infinite α]
    (f : α → ℝ) {a : ℝ} (ha : ∃ x, f x ≤ a)
    (hz : ∀ s : ℝ, 0 < s → Summable fun x => Real.exp (-s * f x)) :
    ∃ p : PMF α, HasSum (fun x => (p x).toReal * f x) a ∧
      extendedEntropy p * ENNReal.ofReal (Real.log 2) =
        ⨅ s : ℝ, ⨅ _ : 0 < s, ENNReal.ofReal (s * a + Real.log (∑' x, Real.exp (-s * f x))) := by
  classical
  by_cases h : ∃ x, f x < a
  · obtain ⟨_, _, p, _, hp⟩ := exists_gibbs_entropy_maximizer f h hz
    exact ⟨p, hp⟩
  push Not at h
  let S := {x | f x = a}
  obtain ⟨x, hx⟩ := ha
  have : Nonempty S := ⟨x, hx.antisymm (h x)⟩
  have hs : S.Finite := by
    have he := (hz 1 one_pos).tendsto_cofinite_zero.eventually
      (gt_mem_nhds (Real.exp_pos (-1 * a)))
    exact (eventually_cofinite.mp he).subset fun y (hy : f y = a) => by simp [hy]
  let := hs.fintype
  let p := (PMF.uniformOfFintype S).map Subtype.val
  have hp : HasSum (fun x => (p x).toReal * f x) a := by
    have ht := (summable_toReal p).hasSum.mul_right a
    rw [tsum_toReal, one_mul] at ht
    refine ht.congr_fun fun y => ?_
    by_cases hy : y ∈ p.support
    · rw [show p = (PMF.uniformOfFintype S).map Subtype.val from rfl, PMF.support_map] at hy
      obtain ⟨z, _, rfl⟩ := hy
      rw [show f z = a from z.property]
    · simp [(p.apply_eq_zero_iff y).mpr hy]
  refine ⟨p, hp, le_antisymm (extendedEntropy_le_iInf_log_partition p f hp le_rfl hz) ?_⟩
  have hc : Tendsto (fun t : ℝ => ∑' y, Real.exp (t * (a - f y))) atTop
      (𝓝 (∑' y, S.indicator (fun _ => (1 : ℝ)) y)) := by
    refine tendsto_tsum_of_dominated_convergence
      ((hz 1 one_pos).mul_left (Real.exp a)) (fun y => ?_) ?_
    · by_cases hy : f y = a
      · simp [hy, S]
      rw [Set.indicator_of_notMem (show y ∉ S from hy)]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr ((h y).lt_of_ne (Ne.symm hy))))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht y
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [h y]
  rw [← tsum_subtype, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hc
  have hl := ENNReal.tendsto_ofReal (hc.log (by positivity))
  unfold p
  rw [extendedEntropy_map_of_injOn _ Subtype.val_injective.injOn, extendedEntropy_eq_ofReal,
    entropy_uniform, Real.logb, ← ENNReal.ofReal_mul' (Real.log_pos one_lt_two).le,
    div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  refine iInf_le_of_le t (iInf_le_of_le ht ?_)
  simp only [exp_mul_sub, tsum_mul_left, Real.log_mul (Real.exp_pos _).ne'
    ((hz t ht).tsum_pos (fun _ => (Real.exp_pos _).le) x (Real.exp_pos _)).ne', Real.log_exp]
  exact le_rfl

end Cslib.Probability.PMF
