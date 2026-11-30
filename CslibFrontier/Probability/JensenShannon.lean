/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.FDivergence
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jensen–Shannon divergence and squared Hellinger distance

Defines the Jensen–Shannon divergence in bits (`jensenShannon`) for arbitrary finite probability
mass functions, establishes its entropy decomposition (`jensenShannon_eq_entropy_sub`), identifies
it with the Csiszár `f`-divergence for `jensenShannonGen` (`ofReal_jensenShannon_eq_efDiv`), and
derives nonnegativity, definiteness, data processing under Markov kernels and deterministic maps,
injective invariance, joint convexity under mixtures, and the quadratic Hellinger comparison
`hellingerSq p q / 2 ≤ jensenShannon p q` (`half_hellingerSq_le_jensenShannon`) from `FDivergence`.

## Main definitions

* `Cslib.Probability.PMF.jensenShannon`: Jensen–Shannon divergence in bits between two finite PMFs.

## Main results

* `Cslib.Probability.PMF.jensenShannon_eq_entropy_sub`: entropy decomposition of `jensenShannon`.
* `Cslib.Probability.PMF.ofReal_jensenShannon_eq_efDiv`: identification as a Csiszár
  `f`-divergence.
* `Cslib.Probability.PMF.jensenShannon_nonneg`, `jensenShannon_self`,
  `jensenShannon_eq_zero_iff`: nonnegativity and definiteness.
* `Cslib.Probability.PMF.jensenShannon_bind_le`, `jensenShannon_map_le`,
  `jensenShannon_map_of_injective`: data processing and injective invariance.
* `Cslib.Probability.PMF.jensenShannon_bind_le_sum`: joint convexity under mixtures.
* `Cslib.Probability.PMF.half_hellingerSq_le_jensenShannon`:
  `hellingerSq p q / 2 ≤ jensenShannon p q`.
-/

public section

namespace Cslib.Probability.PMF

open Cslib.Probability Finset
open scoped ENNReal

variable {α β ι : Type*}

/-! ## Jensen–Shannon divergence and squared Hellinger distance -/

/-- The Jensen–Shannon divergence (in bits) between two finite distributions `p` and `q`,
defined as the mutual information `I(B : Z)` when `B ~ Unif(Bool)` selects `p` (`false`) or
`q` (`true`). -/
noncomputable def jensenShannon [Finite α] (p q : PMF α) : ℝ :=
  mutualInfo ((PMF.uniformOfFintype Bool).bind fun b ↦ (cond b q p).map (b, ·))

/-- Jensen–Shannon divergence is nonnegative. -/
theorem jensenShannon_nonneg [Finite α] (p q : PMF α) : 0 ≤ jensenShannon p q :=
  mutualInfo_nonneg _

/-- Explicit entropy formula for Jensen–Shannon divergence:
`JS(p, q) = H((p + q) / 2) - (H(p) + H(q)) / 2`. -/
theorem jensenShannon_eq_entropy_sub [Finite α] (p q : PMF α) :
    jensenShannon p q =
      entropy ((PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p) -
        (entropy p + entropy q) / 2 := by
  have hmix : ((PMF.uniformOfFintype Bool).bind fun b ↦ (cond b q p).map (b, ·)).map Prod.snd =
      (PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p := by
    rw [PMF.map_bind]
    refine congrArg _ (funext fun b ↦ ?_)
    rw [PMF.map_comp]
    exact PMF.map_id (cond b q p)
  rw [jensenShannon, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hmix,
    conditionalEntropy_bind_pair]
  simp only [Fintype.sum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, Bool.cond_true, Bool.cond_false]
  ring

/-- Identification of Jensen–Shannon divergence (in bits) as a Csiszár `f`-divergence with
generator `jensenShannonGen` and recession slope `1 / 2`. -/
theorem ofReal_jensenShannon_eq_efDiv [Finite α] (p q : PMF α) :
    ENNReal.ofReal (jensenShannon p q) = efDiv jensenShannonGen (1 / 2) p q := by
  let := Fintype.ofFinite α
  have hmix_apply (a : α) :
      (((PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p) a).toReal =
        ((p a).toReal + (q a).toReal) / 2 := by
    rw [bind_apply_toReal, Fintype.sum_bool]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, Bool.cond_true, Bool.cond_false]
    ring
  let term : α → ℝ := fun a =>
    (Real.negMulLog (((p a).toReal + (q a).toReal) / 2) -
      (Real.negMulLog (p a).toReal + Real.negMulLog (q a).toReal) / 2) / Real.log 2
  have hjs_sum : jensenShannon p q = ∑ a, term a := by
    rw [jensenShannon_eq_entropy_sub, entropy_eq_sum, entropy_eq_sum, entropy_eq_sum]
    simp only [term, hmix_apply, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hterm_eq (a : α) :
      ENNReal.ofReal (term a) = efDivTerm jensenShannonGen (1 / 2) (p a) (q a) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rcases eq_or_ne (q a) 0 with hqa | hqa
    · rw [hqa, efDivTerm_zero_right]
      rcases eq_or_ne (p a) 0 with hpa | hpa
      · simp [term, hqa, hpa]
      · have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos hpa (p.apply_ne_top a)
        have hval : term a = (p a).toReal / 2 := by
          simp only [term, hqa, ENNReal.toReal_zero, add_zero, Real.negMulLog_zero]
          rw [Real.negMulLog, Real.negMulLog, Real.log_div hp_pos.ne' two_ne_zero]
          field_simp [hlog2.ne']
          ring
        rw [hval, div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_toReal (p.apply_ne_top a)]
        congr 1
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    · rw [efDivTerm_of_ne_zero _ _ hqa]
      have hq_pos : 0 < (q a).toReal := ENNReal.toReal_pos hqa (q.apply_ne_top a)
      have hval : term a = (q a).toReal * jensenShannonGen ((p a).toReal / (q a).toReal) := by
        simp only [term, jensenShannonGen, Real.negMulLog]
        rcases eq_or_ne (p a) 0 with hpa | hpa
        · simp only [hpa, ENNReal.toReal_zero, zero_add, zero_div, Real.log_zero,
            mul_zero, div_one, neg_zero]
          rw [Real.log_div hq_pos.ne' two_ne_zero]
          field_simp [hlog2.ne']
          ring
        · have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos hpa (p.apply_ne_top a)
          have hpq_pos : 0 < (p a).toReal + (q a).toReal := by linarith
          have h1 : 2 * ((p a).toReal / (q a).toReal) / ((p a).toReal / (q a).toReal + 1) =
              2 * (p a).toReal / ((p a).toReal + (q a).toReal) := by
            field_simp [hq_pos.ne']
          have h2 : 2 / ((p a).toReal / (q a).toReal + 1) =
              2 * (q a).toReal / ((p a).toReal + (q a).toReal) := by
            field_simp [hq_pos.ne']
          rw [h1, h2, Real.log_div (by positivity) hpq_pos.ne',
            Real.log_mul two_ne_zero hp_pos.ne',
            Real.log_div (by positivity) hpq_pos.ne',
            Real.log_mul two_ne_zero hq_pos.ne',
            Real.log_div hpq_pos.ne' two_ne_zero]
          field_simp [hlog2.ne', hq_pos.ne']
          ring
      rw [hval, ENNReal.ofReal_mul hq_pos.le, ENNReal.ofReal_toReal (q.apply_ne_top a)]
  have hterm_nn (a : α) : 0 ≤ term a := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hconc := Real.concaveOn_negMulLog.2 (ENNReal.toReal_nonneg (a := p a))
      (ENNReal.toReal_nonneg (a := q a)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconc
    have hmid : (1 / 2 : ℝ) * (p a).toReal + (1 / 2 : ℝ) * (q a).toReal =
        ((p a).toReal + (q a).toReal) / 2 := by ring
    rw [hmid] at hconc
    exact div_nonneg (by linarith) hlog2.le
  rw [hjs_sum, ENNReal.ofReal_sum_of_nonneg (fun a _ => hterm_nn a), efDiv_eq_tsum, tsum_fintype]
  exact Finset.sum_congr rfl fun a _ => hterm_eq a

/-- A distribution has zero Jensen–Shannon divergence from itself. -/
@[simp]
theorem jensenShannon_self [Finite α] (p : PMF α) : jensenShannon p p = 0 := by
  have h := ofReal_jensenShannon_eq_efDiv p p
  rw [efDiv_self jensenShannonGen_one] at h
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp h) (jensenShannon_nonneg p p)

/-- Jensen–Shannon divergence vanishes if and only if the two distributions are equal. -/
theorem jensenShannon_eq_zero_iff [Finite α] (p q : PMF α) :
    jensenShannon p q = 0 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ jensenShannon_self p⟩
  have hef : efDiv jensenShannonGen (1 / 2) p q = 0 := by
    rw [← ofReal_jensenShannon_eq_efDiv, h, ENNReal.ofReal_zero]
  exact (efDiv_eq_zero_iff_of_strictConvexOn strictConvexOn_jensenShannonGen
    (fun _ ht => jensenShannonGen_nonneg ht) jensenShannonGen_one p q).mp hef

/-- **Data processing inequality** for Jensen–Shannon divergence under a Markov kernel,
derived from `efDiv_bind_le`. -/
theorem jensenShannon_bind_le [Finite α] [Finite β] (p q : PMF α) (K : α → PMF β) :
    jensenShannon (p.bind K) (q.bind K) ≤ jensenShannon p q := by
  have h := efDiv_bind_le isFDivGen_jensenShannonGen p q K
  rw [← ofReal_jensenShannon_eq_efDiv, ← ofReal_jensenShannon_eq_efDiv] at h
  exact (ENNReal.ofReal_le_ofReal_iff (jensenShannon_nonneg p q)).mp h

/-- Deterministic post-processing cannot increase Jensen–Shannon divergence. -/
theorem jensenShannon_map_le [Finite α] [Finite β] (p q : PMF α) (f : α → β) :
    jensenShannon (p.map f) (q.map f) ≤ jensenShannon p q := by
  simpa only [PMF.map, Function.comp_def] using jensenShannon_bind_le p q (fun a => PMF.pure (f a))

/-- Injective relabeling preserves Jensen–Shannon divergence. -/
theorem jensenShannon_map_of_injective [Finite α] [Finite β] (p q : PMF α) {f : α → β}
    (hf : Function.Injective f) :
    jensenShannon (p.map f) (q.map f) = jensenShannon p q := by
  have h := efDiv_map_of_injective jensenShannonGen (1 / 2) p q hf
  rw [← ofReal_jensenShannon_eq_efDiv, ← ofReal_jensenShannon_eq_efDiv] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (jensenShannon_nonneg _ _)
    (jensenShannon_nonneg _ _)).mp h

/-- **Joint convexity** of Jensen–Shannon divergence under finite mixtures, derived from
`efDiv_bind_mixture_le`. -/
theorem jensenShannon_bind_le_sum [Finite ι] [Finite α] (μ : PMF ι) (p q : ι → PMF α) :
    jensenShannon (μ.bind p) (μ.bind q) ≤ ∑' i, (μ i).toReal * jensenShannon (p i) (q i) := by
  let := Fintype.ofFinite ι
  have h := efDiv_bind_mixture_le isFDivGen_jensenShannonGen μ p q
  rw [← ofReal_jensenShannon_eq_efDiv, tsum_fintype] at h
  have hrhs : ∑ i, μ i * efDiv jensenShannonGen (1 / 2) (p i) (q i) =
      ENNReal.ofReal (∑ i, (μ i).toReal * jensenShannon (p i) (q i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun i _ => mul_nonneg ENNReal.toReal_nonneg (jensenShannon_nonneg _ _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ofReal_jensenShannon_eq_efDiv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (μ.apply_ne_top i)]
  rw [hrhs] at h
  rw [tsum_fintype]
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ =>
    mul_nonneg ENNReal.toReal_nonneg (jensenShannon_nonneg _ _))).mp h

/-- Jensen–Shannon divergence (in bits) is at least half the squared Hellinger distance:
`hellingerSq p q / 2 ≤ jensenShannon p q`, derived from `efDiv_mono_gen`. -/
theorem half_hellingerSq_le_jensenShannon [Finite α] (p q : PMF α) :
    hellingerSq p q / 2 ≤ jensenShannon p q := by
  have h := efDiv_mono_gen (f := hellingerSqGen) (g := jensenShannonGen)
    (recF := 1 / 2) (recG := 1 / 2) (c := 2) zero_le_two
    (fun t ht => by linarith [half_hellingerSqGen_le_jensenShannonGen ht])
    (by
      rw [ENNReal.ofReal_ofNat]
      have h1 : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
        rw [one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
      rw [h1]
      exact ENNReal.div_le_of_le_mul (by norm_num)) p q
  rw [← ofReal_hellingerSq_eq_efDiv, ← ofReal_jensenShannon_eq_efDiv,
    ← ENNReal.ofReal_mul zero_le_two] at h
  have hle :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (jensenShannon_nonneg p q))).mp h
  linarith

end Cslib.Probability.PMF
