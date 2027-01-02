/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Foundations.Probability.BinaryEntropy
import CslibFrontier.Probability.Divergence.Coin

/-!
# Continuity of finite divergence at full-support reference laws

For entropy continuity, specialize `Cslib.Probability.PMF.tendsto_entropy_map`
to the identity. Joint continuity can fail on the boundary of the simplex.
-/

public section

namespace Cslib.Probability.PMF

open InformationTheory Filter Real
open scoped ENNReal Topology unitInterval

private lemma klDiv_eq_sum_negMulLog {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype X] (p q : PMF X) (hq : ∀ x, (q x).toReal ≠ 0) :
    klDiv p.toMeasure q.toMeasure = ENNReal.ofReal
      (∑ x, (-negMulLog (p x).toReal - (p x).toReal * log (q x).toReal)) := by
  rw [klDiv_toMeasure_eq_ofReal (p := p) (q := q)
    (fun x _ => (ENNReal.toReal_ne_zero.mp (hq x)).1)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact ForMathlib.mul_log_div_eq_negMulLog_sub (hq x)

/-- [PolyanskiyWu2025], CUP prepublication 2024-08-16, Proposition 4.8,
p. 78. Both laws may vary, provided the limiting reference law has full
support. Convergence is coordinatewise on the finite simplex. -/
theorem tendsto_klDiv_toMeasure {X ι : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite X] {l : Filter ι} {P Q : PMF X} {p q : ι → PMF X}
    (hp : ∀ x, Tendsto (fun i => (p i x).toReal) l (𝓝 (P x).toReal))
    (hq : ∀ x, Tendsto (fun i => (q i x).toReal) l (𝓝 (Q x).toReal))
    (hQ : ∀ x, Q x ≠ 0) :
    Tendsto (fun i => klDiv (p i).toMeasure (q i).toMeasure) l
      (𝓝 (klDiv P.toMeasure Q.toMeasure)) := by
  let := Fintype.ofFinite X
  have h (x : X) : (Q x).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hQ x, Q.apply_ne_top x⟩
  have he : ∀ᶠ i in l, ∀ x, (q i x).toReal ≠ 0 :=
    eventually_all.mpr fun x => (hq x).eventually_ne (h x)
  rw [klDiv_eq_sum_negMulLog P Q h]
  refine (ENNReal.tendsto_ofReal (tendsto_finsetSum _ fun x _ =>
    ((continuous_negMulLog.tendsto _).comp (hp x)).neg.sub
      ((hp x).mul ((hq x).log (h x))))).congr' ?_
  exact he.mono fun i hi => (klDiv_eq_sum_negMulLog (p i) (q i) hi).symm

/-- The warning following [PolyanskiyWu2025], CUP prepublication 2024-08-16,
Proposition 4.8, p. 78. For Bernoulli parameters `1/n` and `2⁻ⁿ`, both
tending to zero, divergence tends to one bit in nats. The formulas need
only hold eventually to avoid indexing conventions at zero. -/
theorem tendsto_klDiv_coin_inv_pow {p q : ℕ → I}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = (n : ℝ)⁻¹)
    (hq : ∀ᶠ n in atTop, (q n : ℝ) = (2 : ℝ)⁻¹ ^ n) :
    Tendsto (fun n => klDiv (coin (p n)).toMeasure (coin (q n)).toMeasure)
      atTop (𝓝 (ENNReal.ofReal (log 2))) := by
  have h₁ : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have ht : Tendsto (fun n : ℕ => -binEntropy (n : ℝ)⁻¹ + log 2 -
      (1 - (n : ℝ)⁻¹) * log (1 - (2 : ℝ)⁻¹ ^ n)) atTop (𝓝 (log 2)) := by
    simpa using (((binEntropy_continuous.tendsto _).comp h₁).neg.add_const (log 2)).sub
      ((h₁.const_sub 1).mul ((h₂.const_sub 1).log (by norm_num)))
  refine (ENNReal.tendsto_ofReal ht).congr' ?_
  filter_upwards [hp, hq, eventually_gt_atTop 0] with n hp' hq' hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h₀ : 0 < (q n : ℝ) := by rw [hq']; positivity
  have h₁ : (q n : ℝ) < 1 := by
    rw [hq']
    exact pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
  rw [klDiv_coin, ite_eq_left (Or.inr ⟨h₀, h₁⟩), binaryKL_eq_neg_binEntropy_sub h₀ h₁,
    hp', hq', log_pow, log_inv, ← mul_assoc, inv_mul_cancel₀ hn', one_mul, sub_neg_eq_add]

/-- Joint continuity of divergence fails even for a binary alphabet when both
laws approach the same point mass (the warning after Proposition 4.8). -/
theorem not_continuousAt_klDiv_coin_zero :
    ¬ ContinuousAt (fun z : I × I => klDiv (coin z.1).toMeasure (coin z.2).toMeasure)
      (0, 0) := by
  intro h
  let p : ℕ → I := fun n => ⟨(n : ℝ)⁻¹, by
    cases n with
    | zero => simp
    | succ n => exact ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩⟩
  let q : ℕ → I := fun n => ⟨(2 : ℝ)⁻¹ ^ n, by positivity,
    pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hp : Tendsto p atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto q atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl := tendsto_klDiv_coin_inv_pow (p := p) (q := q)
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hzero := h.tendsto.comp (hp.prodMk_nhds hq)
  change Tendsto (fun n => klDiv (coin (p n)).toMeasure (coin (q n)).toMeasure)
    atTop (𝓝 (klDiv (coin 0).toMeasure (coin 0).toMeasure)) at hzero
  rw [klDiv_self] at hzero
  exact (ENNReal.ofReal_pos.mpr (log_pos one_lt_two)).ne' (tendsto_nhds_unique hl hzero)

end Cslib.Probability.PMF
