/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.MarketClearing.Basic
public import CslibFrontier.GameTheory.ResourceAllocation.MarketClearing.Efficiency
public import CslibFrontier.GameTheory.ResourceAllocation.MarketClearing.FunctionalForm
public import CslibFrontier.GameTheory.ResourceAllocation.MarketClearing.NashEquilibrium
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth market-clearing mechanisms and optimality of proportional sharing

In Section 21.3 of [Johari2007] (see also [JohariTsitsiklis2009]), a **smooth
market-clearing mechanism** is parameterized by a differentiable demand function
`D : (0, ∞) × [0, ∞) → [0, ∞)` such that for every capacity `C > 0`, user count `R ≥ 2`, and
nonzero bid profile `θ ∈ [0, ∞)^R`, there is a unique market-clearing price `p = p_D(θ) > 0`
satisfying `∑_r D(p, θ_r) = C`. Each user `r` receives `D(p, θ_r)` and pays `p · D(p, θ_r)`.

The class `𝒟` (`IsRegularMarketClearing`, [Johari2007], Definition 21.8) consists of smooth
market-clearing mechanisms whose price-anticipating payoffs are concave for all admissible
utilities (`IsAdmissibleUtility`) and whose demand functions cover `[0, ∞)` at every positive
price. Without assuming proportional sharing in advance, the Johari–Tsitsiklis characterization
theorem ([Johari2007], Theorem 21.10; [JohariTsitsiklis2009]) proves:

1. Every mechanism `D ∈ 𝒟` admits a price-taking competitive equilibrium, and every competitive
   equilibrium solves `SYSTEM` (`IsMarketCompetitiveEquilibrium.isSocialOptimum`,
   `IsRegularMarketClearing.exists_isMarketCompetitiveEquilibrium`).
2. Every mechanism `D ∈ 𝒟` has the separable form `D(p, θ) = θ / B(p)` for a concave, strictly
   increasing, differentiable bijection `B : (0, ∞) → (0, ∞)`
   (`IsRegularMarketClearing.exists_priceScale`), so at market clearing every mechanism in `𝒟`
   allocates proportionally to bids (`IsRegularMarketClearing.marketAllocation_eq_kellyAllocation`).
3. Every mechanism `D ∈ 𝒟` has a unique price-anticipating Nash equilibrium on every admissible
   utility instance with `|ι| ≥ 2` (`IsRegularMarketClearing.existsUnique_isMarketNashEquilibrium`),
   its worst-case Nash efficiency ratio satisfies `efficiencyRatio D ≤ 3 / 4`
   (`IsRegularMarketClearing.efficiencyRatio_le_three_fourths`), and equality
   `efficiencyRatio D = 3 / 4` holds if and only if `D(p, θ) = Δ * θ / p` for some `Δ > 0`, i.e.,
   Kelly's proportional sharing mechanism up to positive scalar rescaling
   (`IsRegularMarketClearing.efficiencyRatio_eq_three_fourths_iff`).

For the power-elasticity family `D_c(p, θ) = θ * p ^ (-1 / c)` (`c ≥ 1`, [Johari2007],
Example 21.9 and Exercises 21.1–21.2), we prove `D_c ∈ 𝒟`
(`isRegularMarketClearing_powerElasticity`) and show that its exact worst-case efficiency ratio is
`elasticityEfficiencyBound c = (2 * √c + 1) / (√c + 1) ^ 2` (`efficiencyRatio_powerElasticity`),
which is strictly decreasing on `[1, ∞)` from `3 / 4` at `c = 1`.

## Main definitions

* `Cslib.GameTheory.IsSmoothMarketClearing`: smooth market-clearing demand function `D(p, θ)`
  ([Johari2007], Definition 21.5).
* `Cslib.GameTheory.clearingPrice`, `Cslib.GameTheory.marketAllocation`,
  `Cslib.GameTheory.marketPayoff`: unique market-clearing price `p_D(θ)`, resulting allocation,
  and quasilinear payoff.
* `Cslib.GameTheory.IsMarketCompetitiveEquilibrium`: price-taking competitive equilibrium under `D`
  ([Johari2007], Definition 21.6).
* `Cslib.GameTheory.IsMarketNashEquilibrium`: price-anticipating Nash equilibrium under `D`
  ([Johari2007], Definition 21.7).
* `Cslib.GameTheory.IsRegularMarketClearing`: the mechanism class `𝒟` ([Johari2007],
  Definition 21.8).
* `Cslib.GameTheory.efficiencyRatio`: worst-case Nash-to-optimum aggregate welfare ratio `ρ(D)`
  ([Johari2007], §21.3, p. 554).
* `Cslib.GameTheory.powerElasticityMechanism`: power-elasticity demand family `θ * p ^ (-1 / c)`
  ([Johari2007], Example 21.9).
* `Cslib.GameTheory.elasticityEfficiencyBound`: worst-case efficiency function
  `G(c) = (2 * √c + 1) / (√c + 1) ^ 2` ([Johari2007], Eq. (21.38) and Figure 21.1).

## Main results

* `Cslib.GameTheory.IsMarketCompetitiveEquilibrium.isSocialOptimum`: every competitive equilibrium
  of a surjective smooth market-clearing mechanism solves `SYSTEM` ([Johari2007], Theorem 21.10(i)).
* `Cslib.GameTheory.IsRegularMarketClearing.exists_isMarketCompetitiveEquilibrium`: existence and
  welfare optimality of a competitive equilibrium for every `D ∈ 𝒟` ([Johari2007],
  Theorem 21.10(i)).
* `Cslib.GameTheory.IsRegularMarketClearing.exists_priceScale`: characterization
  `D(p, θ) = θ / B(p)` with `B : (0, ∞) → (0, ∞)` concave, strictly increasing, differentiable,
  and bijective ([Johari2007], Theorem 21.10(ii); [JohariTsitsiklis2009]).
* `Cslib.GameTheory.IsRegularMarketClearing.marketAllocation_eq_kellyAllocation`: every mechanism
  in `𝒟` allocates proportionally to bids at market clearing ([Johari2007], Eq. (21.29)).
* `Cslib.GameTheory.IsRegularMarketClearing.existsUnique_isMarketNashEquilibrium`: existence and
  uniqueness of the price-anticipating Nash equilibrium for every `D ∈ 𝒟` ([Johari2007],
  Theorem 21.10, Step 6).
* `Cslib.GameTheory.IsRegularMarketClearing.efficiencyRatio_le_three_fourths`: every `D ∈ 𝒟` has
  worst-case efficiency ratio at most `3 / 4` ([Johari2007], Theorem 21.10(iii)).
* `Cslib.GameTheory.IsRegularMarketClearing.efficiencyRatio_eq_three_fourths_iff`: equality
  `efficiencyRatio D = 3 / 4` holds iff `D(p, θ) = Δ * θ / p` for some `Δ > 0` ([Johari2007],
  Theorem 21.10(iii); [JohariTsitsiklis2009]).
* `Cslib.GameTheory.IsRegularMarketClearing.le_efficiencyRatio`,
  `Cslib.GameTheory.IsRegularMarketClearing.exists_nash_welfare_ratio_lt`: lower-bound and
  upper-witness interface for `efficiencyRatio`.
* `Cslib.GameTheory.isSmoothMarketClearing_powerElasticity`,
  `Cslib.GameTheory.isRegularMarketClearing_powerElasticity`,
  `Cslib.GameTheory.clearingPrice_powerElasticity`: smoothness for `c > 0`, membership in `𝒟` for
  `c ≥ 1`, and clearing price of `θ * p ^ (-1 / c)` ([Johari2007], Example 21.9, pp. 553–554).
* `Cslib.GameTheory.isMarketNashEquilibrium_powerElasticity_iff_kkt`: explicit first-order Nash
  equilibrium conditions (21.31)–(21.32) for `powerElasticityMechanism c` ([Johari2007],
  Exercise 21.1(a), p. 567).
* `Cslib.GameTheory.elasticityEfficiencyBound_strictAntiOn`,
  `Cslib.GameTheory.elasticityEfficiencyBound_eq_of_one_lt`: strict decrease and Eq. (21.38) form
  of `G(c)` on `[1, ∞)` ([Johari2007], p. 558).
* `Cslib.GameTheory.pointwise_powerElasticity_bound`,
  `Cslib.GameTheory.IsMarketNashEquilibrium.elasticityEfficiencyBound_mul_welfare_le`,
  `Cslib.GameTheory.efficiencyRatio_powerElasticity`: pointwise efficiency inequality and exact
  worst-case efficiency `ρ(D_c) = G(c)` of `D_c(p, θ) = θ * p ^ (-1 / c)` for `c ≥ 1`
  ([Johari2007], Exercises 21.1–21.2, pp. 567–568).

## References

* [Johari2007]
* [JohariTsitsiklis2009]
-/

public section

open Filter Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Power-elasticity mechanisms `D(p, θ) = θ * p ^ (-1 / c)` (Example 21.9, Ex. 21.1–21.2) -/

section PowerElasticity

/-- The power-elasticity market-clearing mechanism `D(p, θ) = θ * p ^ (-1 / c)` ([Johari2007],
§21.3, Example 21.9). At `c = 1` this recovers Kelly's proportional sharing demand `θ / p`. -/
noncomputable def powerElasticityMechanism (c p θ : ℝ) : ℝ :=
  θ * p ^ (-1 / c)

@[simp]
theorem powerElasticityMechanism_apply (c p θ : ℝ) :
    powerElasticityMechanism c p θ = θ * p ^ (-1 / c) := by
  unfold powerElasticityMechanism
  rfl

private theorem existsUnique_clearingPrice_powerElasticity {ι : Type*} [Fintype ι] {c : ℝ}
    (hc : 0 < c) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    (0 < ((∑ i, θ i) / C) ^ c ∧
        ∑ i, powerElasticityMechanism c (((∑ i, θ i) / C) ^ c) (θ i) = C) ∧
      ∀ p, 0 < p ∧ ∑ i, powerElasticityMechanism c p (θ i) = C →
        p = ((∑ i, θ i) / C) ^ c := by
  have hW_pos := sum_pos_of_nonneg_exists_ne_zero hθ hne
  refine ⟨⟨Real.rpow_pos_of_pos (div_pos hW_pos hC) c, ?_⟩, fun p ⟨hp, hsum⟩ => ?_⟩
  · simp only [powerElasticityMechanism_apply, ← Finset.sum_mul]
    rw [← Real.rpow_mul (div_pos hW_pos hC).le, show c * (-1 / c) = -1 by field_simp [hc.ne'],
      Real.rpow_neg_one]
    field_simp [hW_pos.ne', hC.ne']
  · simp only [powerElasticityMechanism_apply, ← Finset.sum_mul] at hsum
    have hp_rpow : p ^ (-1 / c) = ((∑ i, θ i) / C)⁻¹ := by
      rw [inv_div]
      field_simp [hW_pos.ne'] at hsum ⊢
      linarith
    have h1 := congrArg (· ^ (-c)) hp_rpow
    rw [← Real.rpow_mul hp.le, show -1 / c * -c = 1 by field_simp [hc.ne'], Real.rpow_one,
      Real.inv_rpow (div_pos hW_pos hC).le, Real.rpow_neg (div_pos hW_pos hC).le, inv_inv] at h1
    exact h1

/-- Every `powerElasticityMechanism c` (`c > 0`) is a smooth market-clearing mechanism
(`IsSmoothMarketClearing`). -/
theorem isSmoothMarketClearing_powerElasticity {c : ℝ} (hc : 0 < c) :
    IsSmoothMarketClearing (powerElasticityMechanism c) := by
  refine ⟨?_, fun p hp θ hθ => mul_nonneg hθ (Real.rpow_nonneg hp.le _), ?_⟩
  · rintro ⟨p, θ⟩ ⟨hp, _⟩
    have hp_pos : 0 < p := hp
    exact (differentiableAt_snd.mul (differentiableAt_fst.rpow_const (p := -1 / c)
      (Or.inl hp_pos.ne'))).differentiableWithinAt
  · intro R _ C hC θ hθ hne
    obtain ⟨hpStar, hu⟩ := existsUnique_clearingPrice_powerElasticity hc hC hθ hne
    exact ⟨((∑ r, θ r) / C) ^ c, hpStar, hu⟩

/-- Clearing price of `powerElasticityMechanism c` (`c > 0`):
`clearingPrice (powerElasticityMechanism c) C θ = ((∑ i, θ i) / C) ^ c` ([Johari2007],
Example 21.9, with the inverse exponent `c` of `B(p) = p ^ (1 / c)`). -/
theorem clearingPrice_powerElasticity {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (hcard : 2 ≤ Fintype.card ι) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    clearingPrice (powerElasticityMechanism c) C θ = ((∑ i, θ i) / C) ^ c := by
  rw [(isSmoothMarketClearing_powerElasticity hc).clearingPrice_eq_iff hcard hC hθ hne]
  exact (existsUnique_clearingPrice_powerElasticity hc hC hθ hne).1

private theorem marketPayoff_powerElasticity_eq {R : ℕ} (hR : 2 ≤ R) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) (u : ℝ → ℝ) {θ : Fin R → ℝ}
    (hθ : ∀ s, 0 ≤ θ s) (hne : ∃ s, θ s ≠ 0) (r : Fin R) :
    marketPayoff (powerElasticityMechanism c) ⟨C, fun _ => u⟩ θ r =
      u (C * θ r / ∑ s, θ s) - C ^ (1 - c) * (θ r * (∑ s, θ s) ^ (c - 1)) := by
  have hW_pos := sum_pos_of_nonneg_exists_ne_zero hθ hne
  have hp := clearingPrice_powerElasticity hc (by simpa using hR) hC hθ hne
  have halloc : marketAllocation (powerElasticityMechanism c) C θ r = C * θ r / ∑ s, θ s := by
    rw [marketAllocation_apply, hp, powerElasticityMechanism_apply,
      ← Real.rpow_mul (div_pos hW_pos hC).le, show c * (-1 / c) = -1 by field_simp [hc.ne'],
      Real.rpow_neg_one]
    field_simp [hW_pos.ne', hC.ne']
  rw [marketPayoff_apply, halloc, hp]
  congr 1
  rw [Real.div_rpow hW_pos.le hC.le, sub_eq_add_neg, Real.rpow_add hC, Real.rpow_one,
    Real.rpow_neg hC.le, sub_eq_add_neg, Real.rpow_add hW_pos, Real.rpow_neg_one]
  field_simp [(Real.rpow_pos_of_pos hC c).ne', hW_pos.ne']

/-- **Example 21.9** ([Johari2007], §21.3, p. 553): for every `c ≥ 1`,
`powerElasticityMechanism c` (`D(p, θ) = θ * p ^ (-1 / c)`) belongs to `𝒟`
(`IsRegularMarketClearing`). -/
theorem isRegularMarketClearing_powerElasticity {c : ℝ} (hc : 1 ≤ c) :
    IsRegularMarketClearing (powerElasticityMechanism c) := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  refine ⟨isSmoothMarketClearing_powerElasticity hc_pos, ?_, ?_, fun p hp d hd =>
    ⟨d * p ^ (1 / c), mul_nonneg hd (Real.rpow_nonneg hp.le _), by
      rw [powerElasticityMechanism_apply, mul_assoc, ← Real.rpow_add hp,
        show 1 / c + -1 / c = 0 by ring, Real.rpow_zero, mul_one]⟩⟩
  · intro R hR C hC u _ r θ hzero
    refine ((concaveOn_const (u C) (convex_Ioi 0)).sub
      (((convexOn_rpow hc).subset Ioi_subset_Ici_self (convex_Ioi 0)).smul
        (Real.rpow_nonneg hC.le (1 - c)))).congr fun t (ht_pos : 0 < t) => ?_
    have hupd0 : ∀ s, 0 ≤ Function.update θ r t s := fun s => by
      by_cases hs : s = r
      · subst hs
        simpa using ht_pos.le
      · simp [hs, hzero s hs]
    have hsum_t : ∑ s, Function.update θ r t s = t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), Function.update_self,
        Finset.sum_eq_zero fun s hs => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hs),
            hzero s (Finset.ne_of_mem_erase hs)],
        add_zero]
    rw [marketPayoff_powerElasticity_eq hR hc_pos hC u hupd0 ⟨r, by simp [ht_pos.ne']⟩ r,
      Function.update_self, hsum_t, mul_div_cancel_right₀ _ ht_pos.ne',
      mul_comm t, ← Real.rpow_add_one ht_pos.ne', sub_add_cancel]
    rfl
  · intro R hR C hC u hu r θ hθ ⟨s₀, hs₀_ne, hs₀_nz⟩
    set S := ∑ s ∈ Finset.univ.erase r, θ s
    have hS_pos : 0 < S :=
      (hθ s₀).lt_of_ne' hs₀_nz |>.trans_le <|
        Finset.single_le_sum (fun s _ => hθ s) (Finset.mem_erase.2 ⟨hs₀_ne, Finset.mem_univ _⟩)
    let shift : ℝ →ᵃ[ℝ] ℝ := AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ S
    have hshift_Ioi : Ici (0 : ℝ) ⊆ shift ⁻¹' Ioi 0 := fun t ht =>
      show 0 < t + S by linarith [mem_Ici.1 ht]
    have hprop_conc : ConcaveOn ℝ (Ici 0) (fun t : ℝ => C * t / (t + S)) :=
      ((concaveOn_const C (convex_Ici 0)).sub
        ((((convexOn_zpow (-1)).comp_affineMap shift).subset hshift_Ioi (convex_Ici 0)).smul
          (by positivity : 0 ≤ C * S))).congr fun t (ht : 0 ≤ t) => by
        change C - C * S * (t + S) ^ (-1 : ℤ) = C * t / (t + S)
        rw [zpow_neg_one]
        field_simp [(by linarith : t + S ≠ 0)]
        ring
    have hg_conv : ConvexOn ℝ (Ici 0) (fun t : ℝ => t * (t + S) ^ (c - 1)) := by
      rcases le_or_gt c 2 with hc2 | hc2
      · refine ((((convexOn_rpow hc).comp_affineMap shift).subset (fun t ht => (hshift_Ioi ht).le)
          (convex_Ici 0)).sub ((((Real.concaveOn_rpow (p := c - 1) (by linarith)
            (by linarith)).comp_affineMap shift).subset (fun t ht => (hshift_Ioi ht).le)
              (convex_Ici 0)).smul hS_pos.le)).congr fun t (ht : 0 ≤ t) => ?_
        change (t + S) ^ c - S * (t + S) ^ (c - 1) = t * (t + S) ^ (c - 1)
        rw [show (t + S) ^ c = (t + S) ^ (c - 1) * (t + S) by
          rw [← Real.rpow_add_one (by linarith), sub_add_cancel]]
        ring
      · refine (convexOn_id (convex_Ici 0)).mul
          (((convexOn_rpow (by linarith : 1 ≤ c - 1)).comp_affineMap shift).subset
            (fun t ht => (hshift_Ioi ht).le) (convex_Ici 0))
          (fun _ ht => ht) (fun _ ht => Real.rpow_nonneg (by linarith [mem_Ici.1 ht]) _)
          (monotoneOn_id.monovaryOn fun x hx y hy hxy =>
            Real.rpow_le_rpow (by linarith [mem_Ici.1 hx]) (by linarith) (by linarith))
    have huf_conc : ConcaveOn ℝ (Ici 0) (fun t : ℝ => u (C * t / (t + S))) :=
      ⟨convex_Ici 0, fun x hx y hy a b ha hb hab =>
        have hfx := div_nonneg (mul_nonneg hC.le hx) (by linarith [mem_Ici.1 hx])
        have hfy := div_nonneg (mul_nonneg hC.le hy) (by linarith [mem_Ici.1 hy])
        (hu.concaveOn.2 hfx hfy ha hb hab).trans <| hu.strictMonoOn.monotoneOn
          (add_nonneg (mul_nonneg ha hfx) (mul_nonneg hb hfy))
          (div_nonneg (mul_nonneg hC.le (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)))
            (by nlinarith [mem_Ici.1 hx, mem_Ici.1 hy, smul_eq_mul a x, smul_eq_mul b y]))
          (hprop_conc.2 hx hy ha hb hab)⟩
    refine (huf_conc.sub (hg_conv.smul (Real.rpow_nonneg hC.le (1 - c)))).congr
      fun t (ht0 : 0 ≤ t) => ?_
    obtain ⟨hupd0, hsum_t⟩ := update_nonneg_and_sum hθ r ht0
    rw [marketPayoff_powerElasticity_eq hR hc_pos hC u hupd0
      ⟨s₀, by simp [Function.update_of_ne hs₀_ne, hs₀_nz]⟩ r,
      Function.update_self, hsum_t]
    rfl

private theorem invPriceScale_powerElasticity {c μ : ℝ} (hc : 1 ≤ c) (hμ : 0 < μ) :
    invPriceScale (powerElasticityMechanism c) μ = μ ^ c := by
  obtain ⟨hθ0, hne⟩ := vec2_zero_nonneg_and_ne hμ
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have h1 := (isRegularMarketClearing_powerElasticity hc).clearingPrice_eq_invPriceScale
    le_rfl zero_lt_one hθ0 hne
  have h2 := clearingPrice_powerElasticity hc_pos le_rfl zero_lt_one hθ0 hne
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, div_one]
    at h1 h2
  exact h1.symm.trans h2

private theorem deriv_invPriceScale_powerElasticity {c μ : ℝ} (hc : 1 ≤ c) (hμ : 0 < μ) :
    deriv (invPriceScale (powerElasticityMechanism c)) μ = c * μ ^ (c - 1) := by
  have heq : EqOn (invPriceScale (powerElasticityMechanism c)) (fun y => y ^ c) (Ioi 0) :=
    fun y hy => invPriceScale_powerElasticity hc hy
  exact ((Real.hasDerivAt_rpow_const (Or.inl hμ.ne')).congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem (Ioi_mem_nhds hμ))).deriv

/-- Pointwise bound for Exercise 21.2(b) ([Johari2007], p. 567): for admissible nonnegative `u`,
`c ≥ 1`, and `d, x ∈ [0, C]`,
`G(c) * u x ≤ u d + u'(d) * ((1 - d / C) / (1 + (c - 1) * (d / C))) * (x - d)`. -/
theorem pointwise_powerElasticity_bound {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    (hu0 : 0 ≤ u 0) {c C d x : ℝ} (hc : 1 ≤ c) (hC : 0 < C)
    (hd : d ∈ Icc 0 C) (hx : x ∈ Icc 0 C) :
    elasticityEfficiencyBound c * u x ≤
      u d + derivWithin u (Ici 0) d *
        ((1 - d / C) / (1 + (c - 1) * (d / C))) * (x - d) := by
  set γ := (1 - d / C) / (1 + (c - 1) * (d / C))
  have hden_pos : 0 < 1 + (c - 1) * (d / C) := by nlinarith [div_nonneg hd.1 hC.le]
  have hγ_nonneg : 0 ≤ γ := div_nonneg (sub_nonneg.2 ((div_le_one hC).2 hd.2)) hden_pos.le
  have hγ_le_one : γ ≤ 1 := (div_le_one hden_pos).2 (by nlinarith [div_nonneg hd.1 hC.le])
  have hux_nonneg : 0 ≤ u x := hu0.trans (hu.strictMonoOn.monotoneOn le_rfl hx.1 hx.1)
  have hG_le_one : elasticityEfficiencyBound c ≤ 1 :=
    (elasticityEfficiencyBound_le_three_fourths hc).trans (by norm_num)
  have htan := hu.le_add_derivWithin hd.1 hx.1
  rcases le_or_gt x d with hxd | hdx
  · nlinarith [hu.derivWithin_pos hd.1, mul_le_of_le_one_left hux_nonneg hG_le_one,
      mul_nonneg (mul_nonneg (hu.derivWithin_pos hd.1).le (sub_nonneg.2 hγ_le_one))
        (sub_nonneg.2 hxd)]
  · have hx_pos : 0 < x := hd.1.trans_lt hdx
    set y := d / x
    have hy0 : 0 ≤ y := div_nonneg hd.1 hx_pos.le
    have hy_lt1 : y < 1 := (div_lt_one hx_pos).2 hdx
    have hdC_le_y : d / C ≤ y := div_le_div_of_nonneg_left hd.1 hx_pos hx.2
    set w := (1 - y) / (1 + (c - 1) * y)
    have hden_y : 0 < 1 + (c - 1) * y := by nlinarith
    have hw_le_one : w ≤ 1 := (div_le_one hden_y).2 (by nlinarith)
    have hw_le_γ : w ≤ γ := (div_le_div_iff₀ hden_y hden_pos).2 (by nlinarith)
    have hud_ge : y * u x ≤ u d := by
      have hc0 := hu.concaveOn.2 (le_rfl : (0 : ℝ) ∈ Ici 0) hx.1
        (sub_nonneg.2 hy_lt1.le) hy0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, y, div_mul_cancel₀ _ hx_pos.ne'] at hc0
      nlinarith
    have hF_eq : (1 - w) * y + w = (1 - y) ^ 2 / (1 + (c - 1) * y) + y := by
      dsimp only [w]
      field_simp [hden_y.ne']
      ring
    have hG_le := mul_le_mul_of_nonneg_right (hF_eq ▸ elasticityEfficiencyBound_le_F hc hy0)
      hux_nonneg
    nlinarith [hu.strictMonoOn hd.1 hx.1 hdx,
      mul_le_mul_of_nonneg_left hud_ge (sub_nonneg.2 hw_le_one)]

/-- **First-order Nash equilibrium conditions for `powerElasticityMechanism c`** ([Johari2007],
Exercise 21.1(a), p. 567, specializing Eqs. (21.31)–(21.32) on p. 556 to `Λ(μ) = μ^c` and
`μ Λ'(μ) = c μ^c`): for `c ≥ 1`, `2 ≤ Fintype.card ι`, positive capacity, and admissible utilities,
`θ` is a Nash equilibrium iff `θ ≥ 0`, every user faces positive competing bids, and with
`μ = (∑ j, θ j) / C` and `d = G.allocation θ`,
`U_i'(d_i) (1 - d_i / C) ≤ μ^c (1 + (c - 1) (d_i / C))` for all `i`, with equality whenever
`d_i > 0` (at `d_i = 0`, this reduces to `U_i'(0) ≤ μ^c`, Eq. (21.32)). -/
theorem isMarketNashEquilibrium_powerElasticity_iff_kkt
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 1 ≤ c)
    (hcard : 2 ≤ Fintype.card ι) {G : KellyGame ι} (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) {θ : ι → ℝ} :
    IsMarketNashEquilibrium (powerElasticityMechanism c) G θ ↔
      (∀ i, 0 ≤ θ i) ∧
      (∀ i, 0 < ∑ j ∈ Finset.univ.erase i, θ j) ∧
      (∀ i, derivWithin (G.utility i) (Ici 0) (G.allocation θ i) *
          (1 - G.allocation θ i / G.capacity) ≤
        ((∑ j, θ j) / G.capacity) ^ c * (1 + (c - 1) * (G.allocation θ i / G.capacity))) ∧
      (∀ i, 0 < G.allocation θ i →
        derivWithin (G.utility i) (Ici 0) (G.allocation θ i) *
          (1 - G.allocation θ i / G.capacity) =
        ((∑ j, θ j) / G.capacity) ^ c * (1 + (c - 1) * (G.allocation θ i / G.capacity))) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [(isRegularMarketClearing_powerElasticity hc).isMarketNashEquilibrium_iff_kkt hcard hC hU]
  refine and_congr_right fun hθ0 => and_congr_right fun her => ?_
  set μ := (∑ j, θ j) / G.capacity
  have hμ_pos : 0 < μ := div_pos (sum_pos_of_sum_erase_pos hθ0 her) hC
  have hrhs_eq (y : ℝ) :
      invPriceScale (powerElasticityMechanism c) μ * (1 - y / G.capacity) +
        μ * deriv (invPriceScale (powerElasticityMechanism c)) μ * (y / G.capacity) =
      μ ^ c * (1 + (c - 1) * (y / G.capacity)) := by
    rw [invPriceScale_powerElasticity hc hμ_pos, deriv_invPriceScale_powerElasticity hc hμ_pos,
      show μ * (c * μ ^ (c - 1)) = c * μ ^ c by
        rw [mul_left_comm, mul_comm μ, ← Real.rpow_add_one hμ_pos.ne', sub_add_cancel]]
    ring
  simp only [hrhs_eq]

/-- **Instance-wise welfare guarantee of `powerElasticityMechanism c`** ([Johari2007],
Exercises 21.1 and 21.2(a, b), p. 567): for every `c ≥ 1`, `2 ≤ Fintype.card ι`, positive
capacity, and nonnegative admissible utilities, every Nash equilibrium `θ` of
`powerElasticityMechanism c` achieves at least `elasticityEfficiencyBound c` times the aggregate
welfare of any feasible allocation `x`. -/
theorem IsMarketNashEquilibrium.elasticityEfficiencyBound_mul_welfare_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 1 ≤ c) {G : KellyGame ι}
    {θ : ι → ℝ} (hne : IsMarketNashEquilibrium (powerElasticityMechanism c) G θ)
    (hcard : 2 ≤ Fintype.card ι) (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) (hU0 : ∀ i, 0 ≤ G.utility i 0)
    {x : ι → ℝ} (hx : G.IsFeasibleAllocation x) :
    elasticityEfficiencyBound c * G.welfare x ≤
      G.welfare (marketAllocation (powerElasticityMechanism c) G.capacity θ) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hθ0, herase, hle, heq⟩ :=
    (isMarketNashEquilibrium_powerElasticity_iff_kkt hc hcard hC hU).1 hne
  rw [(isRegularMarketClearing_powerElasticity hc).marketAllocation_eq_kellyAllocation
    hcard hC hθ0 hne.exists_ne_zero]
  set C := G.capacity
  set d := G.allocation θ
  have hW_pos := sum_pos_of_sum_erase_pos hθ0 herase
  have hsum_d : ∑ i, d i = C := G.sum_allocation_eq_capacity hW_pos.ne'
  have hd_feas : G.IsFeasibleAllocation d := G.isFeasibleAllocation_allocation hC.le hθ0
  set lam := ((∑ j, θ j) / C) ^ c
  set modDeriv : ι → ℝ := fun i =>
    derivWithin (G.utility i) (Ici 0) (d i) * ((1 - d i / C) / (1 + (c - 1) * (d i / C)))
  have hden_pos : ∀ i, 0 < 1 + (c - 1) * (d i / C) := fun i => by
    nlinarith [div_nonneg (hd_feas.1 i) hC.le]
  have hmod (i : ι) : modDeriv i =
      derivWithin (G.utility i) (Ici 0) (d i) * (1 - d i / C) / (1 + (c - 1) * (d i / C)) :=
    (mul_div_assoc ..).symm
  have hvi : ∑ i, modDeriv i * (x i - d i) ≤ 0 :=
    calc ∑ i, modDeriv i * (x i - d i)
        ≤ ∑ i, lam * (x i - d i) := Finset.sum_le_sum fun i _ => by
          rcases (hd_feas.1 i).eq_or_lt with hi0 | hi_pos
          · rw [← hi0, sub_zero]
            exact mul_le_mul_of_nonneg_right
              ((hmod i).symm ▸ (div_le_iff₀ (hden_pos i)).2 (by linarith [hle i])) (hx.1 i)
          · rw [show modDeriv i = lam from
              (hmod i).trans ((div_eq_iff (hden_pos i).ne').2 (by linarith [heq i hi_pos]))]
      _ = lam * (∑ i, x i - ∑ i, d i) := by rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (Real.rpow_nonneg (div_pos hW_pos hC).le c) (by linarith [hx.2])
  have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    pointwise_powerElasticity_bound (hU i) (hU0 i) hc hC
      ⟨hd_feas.1 i, G.isFeasibleAllocation_le_capacity hd_feas i⟩
      ⟨hx.1 i, G.isFeasibleAllocation_le_capacity hx i⟩
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_pt
  change elasticityEfficiencyBound c * ∑ i, G.utility i (x i) ≤ ∑ i, G.utility i (d i)
  linarith

/-- **Exact worst-case efficiency of `powerElasticityMechanism c`** ([Johari2007], Exercise 21.2(c),
pp. 567–568): for every `c ≥ 1`, `efficiencyRatio (powerElasticityMechanism c) = G(c)`. -/
theorem efficiencyRatio_powerElasticity {c : ℝ} (hc : 1 ≤ c) :
    efficiencyRatio (powerElasticityMechanism c) = elasticityEfficiencyBound c := by
  have hreg := isRegularMarketClearing_powerElasticity hc
  refine le_antisymm ?_ (hreg.le_efficiencyRatio fun R hR G d θ hC hU hU0 hd hne =>
    hne.elasticityEfficiencyBound_mul_welfare_le hc (by simpa using hR) hC hU hU0 hd.1)
  have h1 := hreg.efficiencyRatio_le_elasticityEfficiencyBound (μ := 1) zero_lt_one
  rw [invPriceScale_powerElasticity hc zero_lt_one,
    deriv_invPriceScale_powerElasticity hc zero_lt_one] at h1
  simpa only [Real.one_rpow, one_mul, mul_one, div_one] using h1

end PowerElasticity

end Cslib.GameTheory
