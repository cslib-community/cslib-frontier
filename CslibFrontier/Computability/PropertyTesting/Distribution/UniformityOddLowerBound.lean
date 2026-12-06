/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Basic
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.IID.Occurrence
import CslibFrontier.Computability.PropertyTesting.Distribution.UniformityLowerBound
import CslibFrontier.Probability.Collision
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-domain uniformity lower bound and Poissonization bridge for distribution testing

This module completes Paninski's `Ω(√n / δ²)` uniformity-testing lower bound [Paninski2008,
Canonne2020] to domains of odd size (and hence all domains of size `n ≥ 2`), transfers it to
closeness testing, and develops the discrete Poissonization and countable-type Hellinger/χ²
machinery used for optimal closeness-testing lower bounds
[ChanDiakonikolasValiantValiant2014, Canonne2022]:

1. **Odd-domain and general-size Paninski lower bound:**
   * For proximity `δ ≤ 1 / 3` on `Option (Fin m × Bool)` (`2 m + 1` points), a randomized padding
     kernel `padOptionKernel m` reduces to the even-domain bound on `Fin m × Bool`
     (`Cslib.DistributionTesting.two_mul_le_of_isTester_uniform_prod`) via `IsTester.bind_pi`.
   * For `1 / 3 < δ ≤ 1 / 2`, embedding `paninskiMixture m (ε := 1) k` via `Option.some` gives a
     distribution at distance `(m + 1) / (2 m + 1) > 1 / 2` from uniform whose excess collision
     probability is bounded by `exp (k² / m) - 1`.
   * Combining both regimes with the even-domain theorem yields `n ≤ 810 k² δ⁴` for every domain
     of size `n ≥ 2` and every `δ ≤ 1 / 2` (`card_le_of_isTester_uniform_odd`,
     `card_le_of_isTester_uniform_of_two_le`).
2. **Uniformity-to-closeness reduction (`card_le_of_isClosenessTester`):**
   * Drawing `k` fresh uniform samples as the second argument turns any `k`-sample closeness
     tester into a `k`-sample uniformity tester (`closenessToUniformTester`), yielding the
     `Ω(√n / δ²)` half of the closeness lower bound on every domain of size `n ≥ 2`.
3. **Discrete Poissonization and fixed-sample coupling:**
   * `poissonPMF r hr : PMF ℕ` with exact mean/variance Chebyshev lower tail
     (`sum_range_poissonPMF_le_four_div`).
   * `normWeightPMF`, `poissonHist`, and the exact multinomial Poissonization identity
     `poissonHist_eq_bind_iid`: independent coordinatewise `Poisson(k * w a)` counts have the exact
     distribution of the empirical histogram of `N ~ Poisson(k * ∑ w)` i.i.d. draws from
     `normWeightPMF w`.
   * `samplePrefix`, `poissonClosenessRule`, and `abs_poissonClosenessRule_sub_acceptProb₂_le`:
     couples any fixed-sample `k'`-closeness tester `T` to a histogram-level randomized rule with
     acceptance-probability discrepancy at most `4 / (k * ∑ w₁) + 4 / (k * ∑ w₂)`.
   * `pairHistEquiv` and `poissonHist_pair_map_equiv`: factors paired `Fin m × Bool` Poisson
     histograms directly into an independent `piFin` product over `Fin m`.
4. **Countable-type Hellinger/χ² product inequality:**
   * Extends `Cslib.Probability.PMF.bhattacharyya` and `hellingerSq` from `Hellinger.lean` to
     `piFin` over arbitrary (possibly infinite) coordinate types (`bhattacharyya_piFin`,
     `hellingerSq_piFin_le_sum`), together with
     `abs_bind_apply_toReal_sub_le_sqrt_two_mul_hellingerSq` and
     `two_mul_hellingerSq_le_tsum_sq_div`.

## Main definitions

* `Cslib.DistributionTesting.closenessToUniformTester`: reduction from closeness testing to
  uniformity testing.
* `Cslib.DistributionTesting.poissonPMF`: discrete Poisson distribution on `ℕ`.
* `Cslib.DistributionTesting.normWeightPMF`: normalized finite `PMF` from nonnegative weights.
* `Cslib.DistributionTesting.poissonHist`: independent coordinatewise Poisson histogram on `α → ℕ`.
* `Cslib.DistributionTesting.samplePrefix`: order-unwrapping kernel recovering `k'` prefix samples
  from a histogram.
* `Cslib.DistributionTesting.poissonClosenessRule`: histogram-level randomized rule induced by a
  fixed-sample closeness tester.
* `Cslib.DistributionTesting.pairHistEquiv`: equivalence pairing histograms on `Fin m × Bool` into
  `Fin m → (ℕ × ℕ) × (ℕ × ℕ)`.

## Main results

* `Cslib.DistributionTesting.card_le_of_isTester_uniform_odd`: Paninski's `Ω(√n / δ²)` uniformity
  lower bound on domains of odd size `n ≥ 3`.
* `Cslib.DistributionTesting.card_le_of_isTester_uniform_of_two_le`: unified `Ω(√n / δ²)`
  uniformity lower bound for all domains of size `n ≥ 2` (even and odd).
* `Cslib.DistributionTesting.card_le_of_isClosenessTester`: `Ω(√n / δ²)` closeness-testing lower
  bound for all domains of size `n ≥ 2`.
* `Cslib.DistributionTesting.sum_range_poissonPMF_le_four_div`: Chebyshev lower-tail bound for
  `poissonPMF`.
* `Cslib.DistributionTesting.poissonHist_eq_bind_iid`: exact Poissonization identity for empirical
  histograms.
* `Cslib.DistributionTesting.abs_poissonClosenessRule_sub_acceptProb₂_le`: Poissonized coupling
  bound for any fixed-sample closeness tester.
* `Cslib.DistributionTesting.poissonHist_pair_map_equiv`: product factorization of paired
  `Fin m × Bool` Poisson histograms.
* `Cslib.DistributionTesting.bhattacharyya_piFin`,
  `Cslib.DistributionTesting.hellingerSq_piFin_le_sum`,
  `Cslib.DistributionTesting.abs_bind_apply_toReal_sub_le_sqrt_two_mul_hellingerSq`,
  `Cslib.DistributionTesting.two_mul_hellingerSq_le_tsum_sq_div`: countable-type Hellinger/χ²
  product and distinguishing bounds.

## References

* [L. Paninski, *A coincidence-based test for uniformity given very sparsely sampled discrete
  data*][Paninski2008]
* [S.-O. Chan, I. Diakonikolas, G. Valiant and P. Valiant, *Optimal algorithms for testing
  closeness of discrete distributions*][ChanDiakonikolasValiantValiant2014]
* [C. L. Canonne, *A Survey on Distribution Testing: Your Data is Big. But is it
  Blue?*][Canonne2020]
* [C. L. Canonne, *Topics and Techniques in Distribution Testing*][Canonne2022]
-/

public section

namespace Cslib.DistributionTesting

open Cslib.Probability.PMF Finset
open scoped BigOperators Cslib.Probability.PMF ENNReal Nat

/-! ### Section 1: Paninski's uniformity lower bound on odd domains and all `n ≥ 2` -/

section OddUniformity

/-- Randomized padding kernel from `Fin m × Bool` to `Option (Fin m × Bool)`: emits `none` with
probability `1 / (2 m + 1)` and `some y` with probability `2 m / (2 m + 1)`. -/
private noncomputable def padOptionKernel (m : ℕ) (y : Fin m × Bool) :
    PMF (Option (Fin m × Bool)) :=
  PMF.ofFintype
    (fun z => match z with
      | none => ENNReal.ofReal ((2 * m + 1 : ℝ)⁻¹)
      | some y' => if y' = y then ENNReal.ofReal ((2 * m : ℝ) / (2 * m + 1 : ℝ)) else 0)
    (by
      have hm : (0 : ℝ) < 2 * m + 1 := by positivity
      rw [Fintype.sum_option, Finset.sum_ite_eq' Finset.univ y]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hsum : (2 * m + 1 : ℝ)⁻¹ + (2 * m : ℝ) / (2 * m + 1 : ℝ) = 1 := by
        field_simp [hm.ne']
        ring
      rw [hsum, ENNReal.ofReal_one])

private theorem bind_padOptionKernel_apply_toReal {m : ℕ}
    (p : PMF (Fin m × Bool)) (z : Option (Fin m × Bool)) :
    (p.bind (padOptionKernel m) z).toReal = match z with
      | none => (2 * m + 1 : ℝ)⁻¹
      | some y => (2 * m : ℝ) / (2 * m + 1 : ℝ) * (p y).toReal := by
  classical
  have hinv_nn : (0 : ℝ) ≤ (2 * m + 1 : ℝ)⁻¹ := by positivity
  have hrat_nn : (0 : ℝ) ≤ (2 * m : ℝ) / (2 * m + 1 : ℝ) := by positivity
  rw [bind_apply_toReal]
  cases z with
  | none =>
    have hpt : ∀ x : Fin m × Bool,
        (p x).toReal * (padOptionKernel m x none).toReal = (p x).toReal * (2 * m + 1 : ℝ)⁻¹ :=
      fun x => by
        simp only [padOptionKernel, PMF.ofFintype_apply, ENNReal.toReal_ofReal hinv_nn]
    simp_rw [hpt, ← Finset.sum_mul, sum_toReal, one_mul]
  | some y =>
    rw [Finset.sum_eq_single y]
    · simp only [padOptionKernel, PMF.ofFintype_apply, ↓reduceIte,
        ENNReal.toReal_ofReal hrat_nn]
      ring
    · intro x _ hxy
      simp [padOptionKernel, PMF.ofFintype_apply, Ne.symm hxy]
    · intro hy
      exact absurd (Finset.mem_univ y) hy

private theorem uniformOfFintype_bind_padOptionKernel (m : ℕ) [NeZero m] :
    (uniformOfFintype (Fin m × Bool)).bind (padOptionKernel m) =
      uniformOfFintype (Option (Fin m × Bool)) := by
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [bind_padOptionKernel_apply_toReal, uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  cases z with
  | none =>
    push_cast
    ring_nf
  | some y =>
    dsimp only
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    field_simp [hm0]

private theorem dist_bind_padOptionKernel_uniform {m : ℕ} [NeZero m] (p : PMF (Fin m × Bool)) :
    dist (p.bind (padOptionKernel m)) (uniformOfFintype (Option (Fin m × Bool))) =
      (2 * m : ℝ) / (2 * m + 1 : ℝ) * dist p (uniformOfFintype (Fin m × Bool)) := by
  rw [← uniformOfFintype_bind_padOptionKernel m, dist_eq, dist_eq, Fintype.sum_option]
  simp only [bind_padOptionKernel_apply_toReal, sub_self, abs_zero, zero_add]
  have hfac : ∀ y : Fin m × Bool,
      |(2 * m : ℝ) / (2 * m + 1 : ℝ) * (p y).toReal -
        (2 * m : ℝ) / (2 * m + 1 : ℝ) * (uniformOfFintype (Fin m × Bool) y).toReal| =
        (2 * m : ℝ) / (2 * m + 1 : ℝ) *
          |(p y).toReal - (uniformOfFintype (Fin m × Bool) y).toReal| := fun y => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  simp_rw [hfac, ← Finset.mul_sum]
  ring

private theorem two_mul_add_one_le_of_isTester_uniform_option_le_third {m : ℕ} [NeZero m] {k : ℕ}
    {T : (Fin k → Option (Fin m × Bool)) → PMF Bool} {δ : ℝ}
    (hT : IsTester T {uniformOfFintype (Option (Fin m × Bool))} δ)
    (hδ0 : 0 < δ) (hδ3 : δ ≤ 1 / 3) :
    (2 * m + 1 : ℝ) ≤ 810 * k ^ 2 * δ ^ 4 := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hden_pos : (0 : ℝ) < 2 * m + 1 := by positivity
  let δ' : ℝ := (2 * m + 1 : ℝ) / (2 * m : ℝ) * δ
  have hrat : (2 * m + 1 : ℝ) / (2 * m : ℝ) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδ'_le : δ' ≤ 1 / 2 := by
    dsimp only [δ']
    nlinarith
  have hT' : IsTester (fun x => (pi fun i => padOptionKernel m (x i)).bind T)
      {uniformOfFintype (Fin m × Bool)} δ' := by
    refine hT.bind_pi (padOptionKernel m) ?_ ?_
    · intro q hq
      rw [Set.mem_singleton_iff.mp hq, uniformOfFintype_bind_padOptionKernel]
      exact Set.mem_singleton _
    · intro p hp q' hq'
      rw [Set.mem_singleton_iff.mp hq', dist_bind_padOptionKernel_uniform]
      have hp' := hp _ (Set.mem_singleton _)
      have hmul : (2 * m : ℝ) / (2 * m + 1 : ℝ) * δ' = δ := by
        dsimp only [δ']
        field_simp [hden_pos.ne']
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left hp' (by positivity)
  have heven := two_mul_le_of_isTester_uniform_prod hT' hδ'_le
  have hrat4 : ((2 * m + 1 : ℝ) / (2 * m : ℝ)) ^ 4 ≤ (3 / 2 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hrat 4
  have hδ'4 : δ' ^ 4 ≤ (81 / 16 : ℝ) * δ ^ 4 := by
    dsimp only [δ']
    rw [mul_pow]
    nlinarith [pow_nonneg hδ0.le 4]
  have h2m : (2 * m : ℝ) ≤ 52 * (81 / 16 : ℝ) * k ^ 2 * δ ^ 4 := by
    nlinarith [sq_nonneg (k : ℝ)]
  nlinarith

private theorem dist_paninski_le_dist_map_some {m : ℕ} [NeZero m] {h1 : |(1 : ℝ)| ≤ 1}
    (σ : Fin m → Bool) :
    dist (paninski h1 σ) (uniformOfFintype (Fin m × Bool)) ≤
      dist ((paninski h1 σ).map Option.some) (uniformOfFintype (Option (Fin m × Bool))) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hden_pos : (0 : ℝ) < 2 * m + 1 := by positivity
  rw [dist_eq, dist_eq, Fintype.sum_option]
  have hnone : (((paninski h1 σ).map Option.some) none).toReal = 0 := by simp [PMF.map_apply]
  have hsome : ∀ y : Fin m × Bool,
      (((paninski h1 σ).map Option.some) (some y)).toReal = (paninski h1 σ y).toReal :=
    fun y => by
      have hmap : ((paninski h1 σ).map Option.some) (some y) = paninski h1 σ y := by
        simp only [PMF.map_apply, Option.some.injEq, tsum_ite_eq']
      rw [hmap]
  have hu_odd : ∀ z : Option (Fin m × Bool),
      (uniformOfFintype (Option (Fin m × Bool)) z).toReal = (2 * m + 1 : ℝ)⁻¹ := fun z => by
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring_nf
  have hu_even : ∀ y : Fin m × Bool,
      (uniformOfFintype (Fin m × Bool) y).toReal = (2 * m : ℝ)⁻¹ := fun y => by
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring_nf
  rw [hnone, hu_odd none, zero_sub, abs_neg, abs_of_pos (inv_pos.2 hden_pos)]
  have hpt : ∀ y : Fin m × Bool,
      |(paninski h1 σ y).toReal - (uniformOfFintype (Fin m × Bool) y).toReal| ≤
        |(((paninski h1 σ).map Option.some) (some y)).toReal -
          (uniformOfFintype (Option (Fin m × Bool)) (some y)).toReal| +
          ((2 * m : ℝ)⁻¹ - (2 * m + 1 : ℝ)⁻¹) := fun y => by
    rw [hsome y, hu_even y, hu_odd (some y)]
    have hgap : 0 ≤ (2 * m : ℝ)⁻¹ - (2 * m + 1 : ℝ)⁻¹ := by
      rw [sub_nonneg]
      exact inv_anti₀ (by positivity) (by linarith)
    have htri := abs_add_le ((paninski h1 σ y).toReal - (2 * m + 1 : ℝ)⁻¹)
      ((2 * m + 1 : ℝ)⁻¹ - (2 * m : ℝ)⁻¹)
    have hrew : ((paninski h1 σ y).toReal - (2 * m + 1 : ℝ)⁻¹) +
        ((2 * m + 1 : ℝ)⁻¹ - (2 * m : ℝ)⁻¹) = (paninski h1 σ y).toReal - (2 * m : ℝ)⁻¹ := by
      ring
    rw [hrew, show |(2 * m + 1 : ℝ)⁻¹ - (2 * m : ℝ)⁻¹| =
        (2 * m : ℝ)⁻¹ - (2 * m + 1 : ℝ)⁻¹ by
      rw [← abs_neg, neg_sub, abs_of_nonneg hgap]] at htri
    exact htri
  have hsum_le := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul] at hsum_le
  have hcorr : ((m * 2 : ℕ) : ℝ) * ((2 * m : ℝ)⁻¹ - (2 * m + 1 : ℝ)⁻¹) =
      (2 * m + 1 : ℝ)⁻¹ := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    push_cast
    field_simp [hm0, hden_pos.ne']
    ring
  rw [hcorr] at hsum_le
  linarith

private theorem bind_iid_paninski_map_some_eq {m k : ℕ} [NeZero m] {h1 : |(1 : ℝ)| ≤ 1} :
    ((uniformOfFintype (Fin m → Bool)).bind fun σ => iid ((paninski h1 σ).map Option.some) k) =
      (paninskiMixture m h1 k).map (fun x : Fin k → Fin m × Bool => fun i => some (x i)) := by
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  by_cases hz : ∃ x : Fin k → Fin m × Bool, (fun i => some (x i)) = z
  · rcases hz with ⟨x, rfl⟩
    have hRHS : ((paninskiMixture m h1 k).map
        (fun x : Fin k → Fin m × Bool => fun i => some (x i))
        (fun i => some (x i))).toReal = (paninskiMixture m h1 k x).toReal := by
      rw [PMF.map_apply, tsum_eq_single x]
      · simp
      · intro x' hx'
        simp only [ite_eq_right_iff]
        intro hEq
        exact absurd (funext fun i => Option.some.inj (congrFun hEq.symm i)) hx'
    rw [hRHS, paninskiMixture_apply_toReal, bind_apply_toReal]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, iid_apply, ENNReal.toReal_prod]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hmap : ((paninski h1 σ).map Option.some) (some (x j)) = paninski h1 σ (x j) := by
      simp only [PMF.map_apply, Option.some.injEq, tsum_ite_eq']
    rw [hmap, paninski_apply_toReal]
  · have hnone_idx : ∃ j : Fin k, z j = none := by
      by_contra hall
      have hsome_all : ∀ i : Fin k, (z i).isSome := fun i =>
        Option.isSome_iff_ne_none.2 fun hi => hall ⟨i, hi⟩
      exact hz ⟨fun i => (z i).get (hsome_all i), funext fun i => Option.some_get (hsome_all i)⟩
    rcases hnone_idx with ⟨j₀, hj₀⟩
    have hLHS0 : (((uniformOfFintype (Fin m → Bool)).bind fun σ =>
        iid ((paninski h1 σ).map Option.some) k) z).toReal = 0 := by
      rw [bind_apply_toReal]
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hiid0 : iid ((paninski h1 σ).map Option.some) k z = 0 := by
        rw [iid_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [hj₀]
        simp [PMF.map_apply]
      simp [hiid0]
    have hRHS0 : ((paninskiMixture m h1 k).map
        (fun x : Fin k → Fin m × Bool => fun i => some (x i)) z).toReal = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
      · simp
      · intro x
        simp only [ite_eq_right_iff]
        intro hEq
        exact absurd ⟨x, hEq.symm⟩ hz
    rw [hLHS0, hRHS0]

private theorem odd_pow_mul_collisionProbability_paninskiMixture_le {m k : ℕ} [NeZero m]
    {h1 : |(1 : ℝ)| ≤ 1} :
    ((m : ℝ) * 2 + 1) ^ k * collisionProbability (paninskiMixture m h1 k) ≤
      Real.exp ((k : ℝ) ^ 2 / (m : ℝ)) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hcoll_pan := collisionProbability_paninskiMixture_le (m := m) h1 k
  have hrat_pow : (((m : ℝ) * 2 + 1) / (2 * (m : ℝ))) ^ k ≤
      Real.exp ((k : ℝ) / (2 * (m : ℝ))) := by
    have hstep : ((m : ℝ) * 2 + 1) / (2 * (m : ℝ)) ≤ Real.exp (1 / (2 * (m : ℝ))) := by
      have hrew : ((m : ℝ) * 2 + 1) / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) + 1 := by
        field_simp
        ring
      rw [hrew]
      exact Real.add_one_le_exp _
    calc (((m : ℝ) * 2 + 1) / (2 * (m : ℝ))) ^ k
        ≤ (Real.exp (1 / (2 * (m : ℝ)))) ^ k := pow_le_pow_left₀ (by positivity) hstep k
      _ = Real.exp ((k : ℝ) * (1 / (2 * (m : ℝ)))) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp ((k : ℝ) / (2 * (m : ℝ))) := by ring_nf
  have hpos2m : (0 : ℝ) < (2 * (m : ℝ)) ^ k := by positivity
  have hcoll_nn : 0 ≤ collisionProbability (paninskiMixture m h1 k) := by
    rw [collisionProbability_eq_sum]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsplit : ((m : ℝ) * 2 + 1) ^ k * collisionProbability (paninskiMixture m h1 k) =
      (((m : ℝ) * 2 + 1) / (2 * (m : ℝ))) ^ k *
        ((2 * (m : ℝ)) ^ k * collisionProbability (paninskiMixture m h1 k)) := by
    rw [div_pow]
    field_simp [hpos2m.ne']
  rw [hsplit]
  calc (((m : ℝ) * 2 + 1) / (2 * (m : ℝ))) ^ k *
        ((2 * (m : ℝ)) ^ k * collisionProbability (paninskiMixture m h1 k))
      ≤ Real.exp ((k : ℝ) / (2 * (m : ℝ))) * Real.exp ((k : ℝ) ^ 2 * 1 ^ 4 / (2 * (m : ℝ))) :=
        mul_le_mul hrat_pow hcoll_pan (mul_nonneg hpos2m.le hcoll_nn) (by positivity)
    _ = Real.exp ((k : ℝ) / (2 * (m : ℝ)) + (k : ℝ) ^ 2 / (2 * (m : ℝ))) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp ((k : ℝ) ^ 2 / (m : ℝ)) := by
        apply Real.exp_le_exp.2
        have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
          exact_mod_cast this
        rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

private theorem two_mul_add_one_le_of_isTester_uniform_option_gt_third {m : ℕ} [NeZero m] {k : ℕ}
    {T : (Fin k → Option (Fin m × Bool)) → PMF Bool} {δ : ℝ}
    (hT : IsTester T {uniformOfFintype (Option (Fin m × Bool))} δ)
    (hδ3 : ¬ δ ≤ 1 / 3) (hδ : δ ≤ 1 / 2) :
    (2 * m + 1 : ℝ) ≤ 810 * k ^ 2 * δ ^ 4 := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hfar : ∀ σ : Fin m → Bool, ∀ q ∈ ({uniformOfFintype (Option (Fin m × Bool))} : Set _),
      δ ≤ dist ((paninski h1 σ).map Option.some) q := by
    intro σ q hq
    rw [Set.mem_singleton_iff.mp hq]
    have hpan := dist_paninski_uniform (m := m) h1 σ
    norm_num at hpan
    linarith [dist_paninski_le_dist_map_some (h1 := h1) σ]
  have h3 : 1 / 3 ≤ dist (iid (uniformOfFintype (Option (Fin m × Bool))) k)
      ((uniformOfFintype (Fin m → Bool)).bind fun σ => iid ((paninski h1 σ).map Option.some) k) :=
    one_third_le_dist_iid_bind hT (Set.mem_singleton _) (uniformOfFintype (Fin m → Bool)) _ hfar
  rw [bind_iid_paninski_map_some_eq, iid_uniformOfFintype, dist_comm] at h3
  have hinj : Function.Injective (fun x : Fin k → Fin m × Bool => fun i => some (x i)) := by
    intro x₁ x₂ hx
    funext i
    exact Option.some.inj (congrFun hx i)
  have hsq := dist_uniform_sq_le
    ((paninskiMixture m h1 k).map (fun x : Fin k → Fin m × Bool => fun i => some (x i)))
  rw [collisionProbability_map_of_injective _ _ hinj] at hsq
  simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat] at hsq
  have hexp_bound :=
    odd_pow_mul_collisionProbability_paninskiMixture_le (m := m) (k := k) (h1 := h1)
  have hx4 : 4 / 13 ≤ (k : ℝ) ^ 2 / (m : ℝ) := by
    by_contra hlt
    rw [not_le] at hlt
    have hexp_le : Real.exp ((k : ℝ) ^ 2 / (m : ℝ)) ≤ 1 / (1 - (k : ℝ) ^ 2 / (m : ℝ)) :=
      Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
    have hdiv_lt : 1 / (1 - (k : ℝ) ^ 2 / (m : ℝ)) < 13 / 9 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    nlinarith
  rw [le_div_iff₀ (by positivity)] at hx4
  have hδ4 : (1 / 81 : ℝ) < δ ^ 4 := by
    have : (1 / 3 : ℝ) ^ 4 < δ ^ 4 :=
      pow_lt_pow_left₀ (lt_of_not_ge hδ3) (by norm_num) (by decide)
    norm_num at this
    exact this
  have hk2_nn : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
  nlinarith

private theorem two_mul_add_one_le_of_isTester_uniform_option {m : ℕ} [NeZero m] {k : ℕ}
    {T : (Fin k → Option (Fin m × Bool)) → PMF Bool} {δ : ℝ}
    (hT : IsTester T {uniformOfFintype (Option (Fin m × Bool))} δ) (hδ : δ ≤ 1 / 2) :
    (2 * m + 1 : ℝ) ≤ 810 * k ^ 2 * δ ^ 4 := by
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · linarith [hT.accept _ (Set.mem_singleton _),
      hT.reject (uniformOfFintype (Option (Fin m × Bool))) fun q hq => by
        simpa [Set.mem_singleton_iff.mp hq] using hδ0]
  by_cases hδ3 : δ ≤ 1 / 3
  · exact two_mul_add_one_le_of_isTester_uniform_option_le_third hT hδ0 hδ3
  · exact two_mul_add_one_le_of_isTester_uniform_option_gt_third hT hδ3 hδ

/-- **Paninski's lower bound for uniformity testing on odd domains** [Paninski2008, Canonne2020]:
on any finite domain `α` of odd size `n ≥ 3`, every `k`-sample uniformity tester with proximity
`δ ≤ 1 / 2` satisfies `n ≤ 810 k² δ⁴`. -/
theorem card_le_of_isTester_uniform_odd {α : Type*} [Fintype α] [Nonempty α]
    (hodd : Odd (Fintype.card α)) (h3 : 3 ≤ Fintype.card α) {k : ℕ}
    {T : (Fin k → α) → PMF Bool} {δ : ℝ} (hT : IsTester T {uniformOfFintype α} δ)
    (hδ : δ ≤ 1 / 2) : (Fintype.card α : ℝ) ≤ 810 * k ^ 2 * δ ^ 4 := by
  obtain ⟨m, hm⟩ := hodd
  have : NeZero m := ⟨by omega⟩
  have hcard : Fintype.card α = Fintype.card (Option (Fin m × Bool)) := by
    rw [hm, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have h := two_mul_add_one_le_of_isTester_uniform_option
    (hT.comp_equiv_uniform (Fintype.equivOfCardEq hcard)) hδ
  rw [hm]
  cast_linarith

/-- **Unified Paninski uniformity-testing lower bound** [Paninski2008, Canonne2020]: on any finite
domain `α` of size `n ≥ 2` (even or odd), every `k`-sample uniformity tester with proximity
`δ ≤ 1 / 2` satisfies `n ≤ 810 k² δ⁴`. -/
theorem card_le_of_isTester_uniform_of_two_le {α : Type*} [Fintype α] [Nonempty α]
    (h2 : 2 ≤ Fintype.card α) {k : ℕ}
    {T : (Fin k → α) → PMF Bool} {δ : ℝ} (hT : IsTester T {uniformOfFintype α} δ)
    (hδ : δ ≤ 1 / 2) : (Fintype.card α : ℝ) ≤ 810 * k ^ 2 * δ ^ 4 := by
  rcases Nat.even_or_odd (Fintype.card α) with heven | hodd
  · have h := card_le_of_isTester_uniform heven hT hδ
    have hnn : 0 ≤ (k : ℝ) ^ 2 * δ ^ 4 := by positivity
    linarith
  · have h3 : 3 ≤ Fintype.card α := by
      obtain ⟨m, hm⟩ := hodd
      omega
    exact card_le_of_isTester_uniform_odd hodd h3 hT hδ

/-! ### Section 2: Uniformity-to-closeness reduction (`Ω(√n / δ²)`) -/

/-- Turn a `k`-sample closeness tester into a `k`-sample uniformity tester by drawing `k` fresh
uniform samples for the second distribution. -/
@[expose] noncomputable def closenessToUniformTester {α : Type*} [Fintype α] [Nonempty α] {k : ℕ}
    (T : (Fin k → α) → (Fin k → α) → PMF Bool) : (Fin k → α) → PMF Bool :=
  fun x => (iid (uniformOfFintype α) k).bind fun y => T x y

theorem acceptProb_closenessToUniformTester {α : Type*} [Fintype α] [Nonempty α] {k : ℕ}
    (T : (Fin k → α) → (Fin k → α) → PMF Bool) (p : PMF α) :
    acceptProb (closenessToUniformTester T) p = acceptProb₂ T p (uniformOfFintype α) := by
  rw [acceptProb_eq, acceptProb₂_eq]
  rfl

theorem isTester_closenessToUniformTester {α : Type*} [Fintype α] [Nonempty α] {k : ℕ}
    {T : (Fin k → α) → (Fin k → α) → PMF Bool} {δ : ℝ} (hT : IsClosenessTester T δ) :
    IsTester (closenessToUniformTester T) {uniformOfFintype α} δ where
  accept p hp := by
    rw [Set.mem_singleton_iff.mp hp, acceptProb_closenessToUniformTester]
    exact hT.accept _
  reject p hp := by
    rw [acceptProb_closenessToUniformTester]
    exact hT.reject p _ (hp _ (Set.mem_singleton _))

/-- **`Ω(√n / δ²)` closeness-testing lower bound** [Paninski2008, Canonne2020]: on any finite
domain `α` of size `n ≥ 2`, every `k`-sample closeness tester with proximity `δ ≤ 1 / 2` satisfies
`n ≤ 810 k² δ⁴`. -/
theorem card_le_of_isClosenessTester {α : Type*} [Fintype α] (h2 : 2 ≤ Fintype.card α) {k : ℕ}
    {T : (Fin k → α) → (Fin k → α) → PMF Bool} {δ : ℝ} (hT : IsClosenessTester T δ)
    (hδ : δ ≤ 1 / 2) : (Fintype.card α : ℝ) ≤ 810 * k ^ 2 * δ ^ 4 := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  exact card_le_of_isTester_uniform_of_two_le h2 (isTester_closenessToUniformTester hT) hδ

end OddUniformity

/-! ### Section 3: Discrete Poisson distribution, exact Poissonization, and fixed-sample coupling -/

section Poissonization

/-- Discrete Poisson distribution with nonnegative real rate `r` on `ℕ`. -/
@[expose] noncomputable def poissonPMF (r : ℝ) (hr : 0 ≤ r) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ)), by
    have hsum : HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / (n.factorial : ℝ)) 1 := by
      have h1 := (NormedSpace.expSeries_div_hasSum_exp r).mul_left (Real.exp (-r))
      have h2 : Real.exp (-r) * Real.exp r = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h3 : HasSum (fun n : ℕ => Real.exp (-r) * (r ^ n / (n.factorial : ℝ))) 1 := by
        simpa only [← Real.exp_eq_exp_ℝ, h2] using h1
      simpa only [mul_div_assoc] using h3
    have htsum : ∑' n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum.summable, hsum.tsum_eq,
        ENNReal.ofReal_one]
    have hhs : HasSum (fun n : ℕ => ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ)))
        (∑' n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ))) :=
      CompleteLattice.summable.hasSum
    rwa [htsum] at hhs⟩

theorem poissonPMF_apply_toReal (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    (poissonPMF r hr n).toReal = Real.exp (-r) * r ^ n / (n.factorial : ℝ) :=
  ENNReal.toReal_ofReal (by positivity)

theorem poissonPMF_zero : poissonPMF 0 le_rfl = PMF.pure 0 := by
  ext n
  cases n with
  | zero =>
    rw [PMF.pure_apply]
    simp only [↓reduceIte]
    change ENNReal.ofReal (Real.exp (-0) * 0 ^ 0 / ((0 : ℕ).factorial : ℝ)) = 1
    norm_num
  | succ n =>
    rw [PMF.pure_apply]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    change ENNReal.ofReal (Real.exp (-0) * 0 ^ (n + 1) / (((n + 1 : ℕ).factorial) : ℝ)) = 0
    simp

theorem poissonPMF_apply_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < (poissonPMF r hr.le n).toReal := by
  rw [poissonPMF_apply_toReal]
  positivity

private theorem hasSum_poissonPMF_mul_const (r : ℝ) (hr : 0 ≤ r) (c : ℝ) :
    HasSum (fun n : ℕ => (poissonPMF r hr n).toReal * c) c := by
  have h0 := (summable_toReal (poissonPMF r hr)).hasSum.mul_right c
  rwa [tsum_toReal, one_mul] at h0

private theorem hasSum_poissonPMF_mul_nat (r : ℝ) (hr : 0 ≤ r) :
    HasSum (fun n : ℕ => (poissonPMF r hr n).toReal * (n : ℝ)) r := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  convert hasSum_poissonPMF_mul_const r hr r using 1
  funext n
  rw [poissonPMF_apply_toReal, poissonPMF_apply_toReal, Nat.factorial_succ]
  push_cast
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hne, hfac]
  ring

private theorem hasSum_poissonPMF_mul_falling2 (r : ℝ) (hr : 0 ≤ r) :
    HasSum (fun n : ℕ => (poissonPMF r hr n).toReal * ((n : ℝ) * ((n : ℝ) - 1))) (r ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    sub_self, zero_mul, mul_zero, add_zero, sub_zero]
  convert hasSum_poissonPMF_mul_const r hr (r ^ 2) using 1
  funext n
  rw [poissonPMF_apply_toReal, poissonPMF_apply_toReal, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hne2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hne1, hne2, hfac]
  ring

private theorem hasSum_poissonPMF_sq_sub (r : ℝ) (hr : 0 ≤ r) :
    HasSum (fun n : ℕ => (poissonPMF r hr n).toReal * ((n : ℝ) - r) ^ 2) r := by
  have hcomb := ((hasSum_poissonPMF_mul_falling2 r hr).add
    ((hasSum_poissonPMF_mul_nat r hr).mul_right (1 - 2 * r))).add
    (hasSum_poissonPMF_mul_const r hr (r ^ 2))
  have heq : (fun n : ℕ => (poissonPMF r hr n).toReal * ((n : ℝ) - r) ^ 2) =
      fun n => (poissonPMF r hr n).toReal * ((n : ℝ) * ((n : ℝ) - 1)) +
        (poissonPMF r hr n).toReal * (n : ℝ) * (1 - 2 * r) +
        (poissonPMF r hr n).toReal * r ^ 2 := by
    funext n
    ring
  rw [heq]
  convert hcomb using 1
  ring

private theorem sum_range_poissonPMF_le_one (r : ℝ) (hr : 0 ≤ r) (k' : ℕ) :
    ∑ n ∈ Finset.range k', (poissonPMF r hr n).toReal ≤ 1 := by
  have h := (summable_toReal (poissonPMF r hr)).sum_le_tsum
    (Finset.range k') (fun _ _ => ENNReal.toReal_nonneg)
  rwa [tsum_toReal] at h

/-- **Chebyshev lower-tail bound for `poissonPMF`**: if `0 < r` and `k ≤ r / 2`, then
`Pr[N < k] ≤ 4 / r`. -/
theorem sum_range_poissonPMF_le_four_div {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : (k : ℝ) ≤ r / 2) :
    ∑ n ∈ Finset.range k, (poissonPMF r hr.le n).toReal ≤ 4 / r := by
  have hvar := hasSum_poissonPMF_sq_sub r hr.le
  have hle_var : ∑ n ∈ Finset.range k, (poissonPMF r hr.le n).toReal * ((n : ℝ) - r) ^ 2 ≤ r :=
    hvar.summable.sum_le_tsum (Finset.range k) (fun n _ => by positivity) |>.trans_eq hvar.tsum_eq
  have hlow : (r / 2) ^ 2 * ∑ n ∈ Finset.range k, (poissonPMF r hr.le n).toReal ≤
      ∑ n ∈ Finset.range k, (poissonPMF r hr.le n).toReal * ((n : ℝ) - r) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnlt : n < k := Finset.mem_range.1 hn
    have hsq : (r / 2) ^ 2 ≤ ((n : ℝ) - r) ^ 2 := by cast_nlinarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
  have hquad : (r / 2) ^ 2 * ∑ n ∈ Finset.range k, (poissonPMF r hr.le n).toReal ≤ r :=
    hlow.trans hle_var
  rw [le_div_iff₀ hr]
  nlinarith

/-- Normalized finite probability distribution from nonnegative weights with positive total sum. -/
@[expose] noncomputable def normWeightPMF {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hS : 0 < ∑ a, w a) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (w a / ∑ b, w b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => div_nonneg (hw a) hS.le, ← Finset.sum_div,
      div_self hS.ne', ENNReal.ofReal_one])

theorem normWeightPMF_apply_toReal {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hS : 0 < ∑ a, w a) (a : α) :
    (normWeightPMF w hw hS a).toReal = w a / ∑ b, w b :=
  ENNReal.toReal_ofReal (div_nonneg (hw a) hS.le)

/-- Independent coordinatewise Poisson histogram `c : α → ℕ` with rates `k * w a`. -/
@[expose] noncomputable def poissonHist {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (k : ℝ) (hk : 0 ≤ k) : PMF (α → ℕ) :=
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  (piFin fun i : Fin (Fintype.card α) =>
    poissonPMF (k * w (e.symm i)) (mul_nonneg hk (hw _))).map (fun f a => f (e a))

theorem poissonHist_apply {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (k : ℝ) (hk : 0 ≤ k) (c : α → ℕ) :
    poissonHist w hw k hk c = ∏ a, poissonPMF (k * w a) (mul_nonneg hk (hw a)) (c a) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  change ((piFin fun i : Fin (Fintype.card α) =>
    poissonPMF (k * w (e.symm i)) (mul_nonneg hk (hw _))).map (fun f a => f (e a))) c = _
  have hmap : ((piFin fun i : Fin (Fintype.card α) =>
      poissonPMF (k * w (e.symm i)) (mul_nonneg hk (hw _))).map (fun f a => f (e a))) c =
      (piFin fun i : Fin (Fintype.card α) =>
        poissonPMF (k * w (e.symm i)) (mul_nonneg hk (hw _))) (fun i => c (e.symm i)) := by
    rw [PMF.map_apply, tsum_eq_single (fun i => c (e.symm i))]
    · simp [e.symm_apply_apply]
    · intro f hf
      simp only [ite_eq_right_iff]
      intro hfc
      have hfeq : f = fun i => c (e.symm i) := by
        funext i
        simpa [e.apply_symm_apply] using congrFun hfc.symm (e.symm i)
      exact absurd hfeq hf
  rw [hmap, piFin_apply]
  exact Fintype.prod_equiv e.symm _ _ fun _ => rfl

private theorem card_filter_eq_occurrenceCount {α : Type*} [DecidableEq α] {N : ℕ}
    (x : Fin N → α) (a : α) :
    (Finset.univ.filter fun i : Fin N => x i = a).card = occurrenceCount x a := by
  have hR : ((Finset.univ.filter fun i : Fin N => x i = a).card : ℝ) = occurrenceCount x a := by
    rw [occurrenceCount_eq_sum, Finset.sum_boole]
  exact_mod_cast hR

private theorem card_histFiber_filter_head_eq {α : Type*} [Fintype α] [DecidableEq α]
    {N : ℕ} (c : α → ℕ) (a₀ : α) (hpos : 0 < c a₀) :
    ((Finset.univ.filter fun x : Fin (N + 1) → α => ∀ a, occurrenceCount x a = c a).filter
        fun x => x 0 = a₀).card =
      (Finset.univ.filter fun y : Fin N → α =>
        ∀ a, occurrenceCount y a = Function.update c a₀ (c a₀ - 1) a).card := by
  refine Finset.card_bij (fun x _ => Fin.tail x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxF, hx0⟩ := Finset.mem_filter.1 hx
    have hxocc := (Finset.mem_filter.1 hxF).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a => ?_⟩
    have hcons := occurrenceCount_cons (x 0) (Fin.tail x) a
    rw [Fin.cons_self_tail, hx0] at hcons
    have hconsN : occurrenceCount x a =
        (if a₀ = a then 1 else 0) + occurrenceCount (Fin.tail x) a := by
      exact_mod_cast hcons
    have hca := hxocc a
    by_cases ha : a = a₀
    · subst ha
      simp only [↓reduceIte, Function.update_self] at hconsN ⊢
      omega
    · simp only [Ne.symm ha, ↓reduceIte, zero_add, Function.update_of_ne ha] at hconsN ⊢
      omega
  · intro x₁ hx₁ x₂ hx₂ htail
    funext i
    refine Fin.cases ?_ (fun j => congrFun htail j) i
    exact (Finset.mem_filter.1 hx₁).2.trans (Finset.mem_filter.1 hx₂).2.symm
  · intro y hy
    have hyocc := (Finset.mem_filter.1 hy).2
    refine ⟨Fin.cons a₀ y, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun a => ?_⟩, by simp⟩, by simp⟩
    have hconsN : occurrenceCount (Fin.cons a₀ y) a =
        (if a₀ = a then 1 else 0) + occurrenceCount y a := by
      exact_mod_cast occurrenceCount_cons a₀ y a
    rw [hconsN, hyocc a]
    by_cases ha : a = a₀
    · subst ha
      simp only [↓reduceIte, Function.update_self]
      omega
    · simp only [Ne.symm ha, ↓reduceIte, zero_add, Function.update_of_ne ha]

private theorem prod_factorial_eq_mul_update_pred {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → ℕ) (a₀ : α) (hpos : 0 < c a₀) :
    ∏ a, (c a).factorial = c a₀ * ∏ a, (Function.update c a₀ (c a₀ - 1) a).factorial := by
  let c' : α → ℕ := Function.update c a₀ (c a₀ - 1)
  rw [← Finset.mul_prod_erase Finset.univ (fun a => (c a).factorial) (Finset.mem_univ a₀),
    ← Finset.mul_prod_erase Finset.univ (fun a => (c' a).factorial) (Finset.mem_univ a₀)]
  have her : ∏ a ∈ Finset.univ.erase a₀, (c' a).factorial =
      ∏ a ∈ Finset.univ.erase a₀, (c a).factorial :=
    Finset.prod_congr rfl fun a ha => by
      rw [show c' a = c a from Function.update_of_ne (Finset.mem_erase.1 ha).1 _ _]
  rw [her, show c' a₀ = c a₀ - 1 from Function.update_self a₀ _ c, ← mul_assoc,
    Nat.mul_factorial_pred hpos.ne']

/-- Multinomial fiber cardinality: the number of `N`-tuples with empirical histogram `c`
satisfies `#{x | occurrenceCount x = c} * ∏ a, (c a)! = N!`. -/
private theorem card_histFiber_mul_prod_factorial {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (N : ℕ) (c : α → ℕ), ∑ a, c a = N →
      (Finset.univ.filter fun x : Fin N → α => ∀ a, occurrenceCount x a = c a).card *
        ∏ a, (c a).factorial = N.factorial
  | 0, c, hsum => by
    have hc0 : ∀ a, c a = 0 := fun a =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)).trans hsum.le)
    have hfilt : (Finset.univ.filter fun x : Fin 0 → α => ∀ a, occurrenceCount x a = c a) =
        Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro a
      rw [hc0 a, ← card_filter_eq_occurrenceCount]
      simp
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_mul]
    simp [hc0]
  | N + 1, c, hsum => by
    let F := Finset.univ.filter fun x : Fin (N + 1) → α => ∀ a, occurrenceCount x a = c a
    have hpart : F.card = ∑ a₀ : α, (F.filter fun x => x 0 = a₀).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    have hslice : ∀ a₀ : α,
        (F.filter fun x => x 0 = a₀).card * ∏ a, (c a).factorial = c a₀ * N.factorial := by
      intro a₀
      rcases Nat.eq_zero_or_pos (c a₀) with h0 | hpos
      · have hemp : (F.filter fun x => x 0 = a₀) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          obtain ⟨hxF, hx0⟩ := Finset.mem_filter.1 hx
          have hocc := (Finset.mem_filter.1 hxF).2 a₀
          have h1 : 1 ≤ occurrenceCount x a₀ := by
            rw [← card_filter_eq_occurrenceCount]
            exact Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0⟩⟩
          omega
        simp [hemp, h0]
      · let c' : α → ℕ := Function.update c a₀ (c a₀ - 1)
        have hsum' : ∑ a, c' a = N := by
          have h1 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ a₀)
          have h2 := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ a₀)
          have her : ∑ a ∈ Finset.univ.erase a₀, c' a = ∑ a ∈ Finset.univ.erase a₀, c a :=
            Finset.sum_congr rfl fun a ha =>
              Function.update_of_ne (Finset.mem_erase.1 ha).1 _ _
          have hc'a : c' a₀ = c a₀ - 1 := Function.update_self a₀ _ c
          omega
        have hih := card_histFiber_mul_prod_factorial N c' hsum'
        rw [card_histFiber_filter_head_eq c a₀ hpos, prod_factorial_eq_mul_update_pred c a₀ hpos,
          ← mul_assoc, mul_comm _ (c a₀), mul_assoc, hih]
    calc F.card * ∏ a, (c a).factorial
        = ∑ a₀ : α, (F.filter fun x => x 0 = a₀).card * ∏ a, (c a).factorial := by
          rw [hpart, Finset.sum_mul]
      _ = ∑ a₀ : α, c a₀ * N.factorial := Finset.sum_congr rfl fun a₀ _ => hslice a₀
      _ = (∑ a₀ : α, c a₀) * N.factorial := (Finset.sum_mul _ _ _).symm
      _ = (N + 1) * N.factorial := by rw [hsum]
      _ = (N + 1).factorial := (Nat.factorial_succ N).symm

private theorem histFiber_nonempty {α : Type*} [Fintype α] [DecidableEq α] (c : α → ℕ) :
    Nonempty { x : Fin (∑ a, c a) → α // ∀ a, occurrenceCount x a = c a } := by
  have hmul := card_histFiber_mul_prod_factorial (∑ a, c a) c rfl
  have hpos : 0 < (Finset.univ.filter fun x : Fin (∑ a, c a) → α =>
      ∀ a, occurrenceCount x a = c a).card := by
    by_contra h0
    have h0' : (Finset.univ.filter fun x : Fin (∑ a, c a) → α =>
        ∀ a, occurrenceCount x a = c a).card = 0 := by omega
    rw [h0', zero_mul] at hmul
    exact (Nat.factorial_ne_zero _) hmul.symm
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
  exact ⟨⟨x, (Finset.mem_filter.1 hx).2⟩⟩

private theorem iid_apply_eq_prod_pow {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) {N : ℕ} (x : Fin N → α) :
    iid p N x = ∏ a : α, (p a) ^ occurrenceCount x a := by
  rw [iid_apply]
  have hpart : ∏ i : Fin N, p (x i) =
      ∏ a : α, ∏ i ∈ Finset.univ.filter (fun i : Fin N => x i = a), p (x i) := by
    rw [← Finset.prod_biUnion]
    · congr 1
      ext i
      simp
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  rw [hpart]
  refine Finset.prod_congr rfl fun a _ => ?_
  calc ∏ i ∈ Finset.univ.filter (fun i : Fin N => x i = a), p (x i)
      = ∏ _i ∈ Finset.univ.filter (fun i : Fin N => x i = a), p a :=
        Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    _ = (p a) ^ occurrenceCount x a := by
        rw [Finset.prod_const, card_filter_eq_occurrenceCount]

/-- **Exact Poissonization identity**: independent coordinatewise `Poisson(k * w a)` counts have
the exact law of the empirical histogram of `N ~ Poisson(k * ∑ w)` i.i.d. draws from
`normWeightPMF w`. -/
theorem poissonHist_eq_bind_iid {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hS : 0 < ∑ a, w a) (k : ℝ) (hk : 0 ≤ k) :
    poissonHist w hw k hk =
      (poissonPMF (k * ∑ a, w a) (mul_nonneg hk hS.le)).bind fun N =>
        (iid (normWeightPMF w hw hS) N).map (fun x => occurrenceCount x) := by
  ext c
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  set S : ℝ := ∑ a, w a with hS_def
  set N₀ : ℕ := ∑ a, c a with hN₀_def
  have hLHS : (poissonHist w hw k hk c).toReal =
      Real.exp (-(k * S)) * k ^ N₀ * ∏ a, (w a ^ c a / (c a).factorial) := by
    rw [poissonHist_apply, ENNReal.toReal_prod]
    have hpt : ∀ a : α,
        (poissonPMF (k * w a) (mul_nonneg hk (hw a)) (c a)).toReal =
          (Real.exp (-(k * w a)) * k ^ c a) * (w a ^ c a / ((c a).factorial : ℝ)) := fun a => by
      rw [poissonPMF_apply_toReal, mul_pow]
      ring
    simp_rw [hpt, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
      ← Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [bind_apply_toReal_tsum, tsum_eq_single N₀]
  · rw [poissonPMF_apply_toReal, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · have hterm : ∀ (x : Fin N₀ → α) (inst : Decidable (c = occurrenceCount x)),
          (@ite _ (c = occurrenceCount x) inst (iid (normWeightPMF w hw hS) N₀ x) 0).toReal =
            if ∀ a, occurrenceCount x a = c a then (∏ a, w a ^ c a) / S ^ N₀ else 0 :=
        fun x inst => by
          split_ifs with h1 h2 h2
          · rw [iid_apply_eq_prod_pow, ENNReal.toReal_prod]
            simp_rw [ENNReal.toReal_pow, normWeightPMF_apply_toReal, h2, div_pow,
              Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
            rfl
          · exact absurd (fun a => congrFun h1.symm a) h2
          · exact absurd (funext fun a => (h2 a).symm) h1
          · simp
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hmultR : ((Finset.univ.filter fun x : Fin N₀ → α =>
          ∀ a, occurrenceCount x a = c a).card : ℝ) * ∏ a, ((c a).factorial : ℝ) =
          (N₀.factorial : ℝ) := by
        exact_mod_cast card_histFiber_mul_prod_factorial N₀ c rfl
      have hfac_ne : (N₀.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N₀)
      have hprod_ne : (∏ a : α, ((c a).factorial : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun a _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (c a))
      have hcard_eq : ((Finset.univ.filter fun x : Fin N₀ → α =>
          ∀ a, occurrenceCount x a = c a).card : ℝ) =
          (N₀.factorial : ℝ) / ∏ a, ((c a).factorial : ℝ) :=
        eq_div_of_mul_eq hprod_ne hmultR
      rw [hLHS, hcard_eq, Finset.prod_div_distrib, mul_pow, ← hS_def]
      field_simp [hS.ne', hfac_ne, hprod_ne]
    · intro x _
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top
  · intro N hN
    suffices ((iid (normWeightPMF w hw hS) N).map (fun x => occurrenceCount x) c) = 0 by
      simp [this]
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
    intro x
    simp only [ite_eq_right_iff]
    intro hcx
    have hsum_eq : N₀ = N := by
      rw [hN₀_def, hcx]
      exact sum_occurrenceCount x
    exact absurd hsum_eq.symm hN

/-- Order-unwrapping kernel: if a histogram `c : α → ℕ` has total count `N = ∑ a, c a ≥ k'`, draw
a uniformly random `N`-tuple with histogram `c` and return its first `k'` samples; otherwise return
`none`. -/
noncomputable def samplePrefix {α : Type*} [Fintype α] [DecidableEq α]
    (k' : ℕ) (c : α → ℕ) : PMF (Option (Fin k' → α)) :=
  if h : k' ≤ ∑ a, c a then
    letI : Nonempty { x : Fin (∑ a, c a) → α // ∀ a, occurrenceCount x a = c a } :=
      histFiber_nonempty c
    (uniformOfFintype { x : Fin (∑ a, c a) → α // ∀ a, occurrenceCount x a = c a }).map
      fun x => some fun i : Fin k' => x.val ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  else
    PMF.pure none

private theorem iid_map_take {α : Type*} {N k' : ℕ} (h : k' ≤ N) (p : PMF α) :
    (iid p N).map (fun x : Fin N → α => fun i : Fin k' => x ⟨i.val, lt_of_lt_of_le i.isLt h⟩) =
      iid p k' := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  ext y
  have h1 : (iid p (k' + r)).map (fun x : Fin (k' + r) → α =>
      fun i : Fin k' => x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right k' r)⟩) =
      ((iid p k').bind fun x₁ => (iid p r).map fun x₂ => Fin.append x₁ x₂).map
        (fun x : Fin (k' + r) → α =>
          fun i : Fin k' => x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right k' r)⟩) := by
    congr 1
    ext x
    rw [PMF.bind_apply, tsum_eq_single (fun i : Fin k' => x (Fin.castAdd r i))]
    · rw [PMF.map_apply, tsum_eq_single (fun j : Fin r => x (Fin.natAdd k' j))]
      · have happ : Fin.append (fun i : Fin k' => x (Fin.castAdd r i))
            (fun j : Fin r => x (Fin.natAdd k' j)) = x := by
          funext t
          refine Fin.addCases (fun i => by simp) (fun j => by simp) t
        simp only [happ, ↓reduceIte, iid_apply, Fin.prod_univ_add]
      · intro x₂ hx₂
        simp only [ite_eq_right_iff]
        intro hEq
        have hright : x₂ = fun j : Fin r => x (Fin.natAdd k' j) := by
          funext j
          simpa [Fin.append_right] using congrFun hEq.symm (Fin.natAdd k' j)
        exact absurd hright hx₂
    · intro x₁ hx₁
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro x₂
      simp only [ite_eq_right_iff]
      intro hEq
      have hleft : x₁ = fun i : Fin k' => x (Fin.castAdd r i) := by
        funext i
        simpa [Fin.append_left] using congrFun hEq.symm (Fin.castAdd r i)
      exact absurd hleft hx₁
  rw [h1, PMF.map_bind]
  have hinner : ∀ x₁ : Fin k' → α,
      ((iid p r).map fun x₂ => Fin.append x₁ x₂).map
        (fun x : Fin (k' + r) → α =>
          fun i : Fin k' => x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right k' r)⟩) =
        PMF.pure x₁ := fun x₁ => by
    rw [PMF.map_comp]
    have hconst : (fun x : Fin (k' + r) → α =>
        fun i : Fin k' => x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right k' r)⟩) ∘
        (fun x₂ => Fin.append x₁ x₂) = Function.const _ x₁ := by
      funext x₂ i
      change Fin.append x₁ x₂ (Fin.castAdd r i) = x₁ i
      exact Fin.append_left x₁ x₂ i
    rw [hconst, PMF.map_const]
  simp only [hinner, PMF.bind_pure]

private theorem occurrenceCount_comp_cast {α : Type*} [DecidableEq α] {M N : ℕ}
    (h : M = N) (z : Fin N → α) (a : α) :
    occurrenceCount (z ∘ Fin.cast h) a = occurrenceCount z a := by
  have hR : (occurrenceCount (z ∘ Fin.cast h) a : ℝ) = occurrenceCount z a := by
    simp only [occurrenceCount_eq_sum]
    exact Equiv.sum_comp (finCongr h) fun i => if z i = a then (1 : ℝ) else 0
  exact_mod_cast hR

private theorem samplePrefix_occurrenceCount_some_eq {α : Type*} [Fintype α] [DecidableEq α]
    {N k' : ℕ} (h : k' ≤ N) (x : Fin N → α) (y : Fin k' → α) :
    let take : (Fin N → α) → (Fin k' → α) := fun z i => z ⟨i.val, lt_of_lt_of_le i.isLt h⟩
    let fiber : Finset (Fin N → α) :=
      Finset.univ.filter fun z => occurrenceCount z = occurrenceCount x
    samplePrefix k' (occurrenceCount x) (some y) =
      ((fiber.filter fun z => take z = y).card : ℝ≥0∞) / (fiber.card : ℝ≥0∞) := by
  intro take fiber
  have hsum : ∑ a, occurrenceCount x a = N := sum_occurrenceCount x
  have hk_le : k' ≤ ∑ a, occurrenceCount x a := hsum.symm ▸ h
  let : Nonempty { z : Fin (∑ a, occurrenceCount x a) → α //
      ∀ a, occurrenceCount z a = occurrenceCount x a } := histFiber_nonempty _
  let heq_sub : { z : Fin (∑ a, occurrenceCount x a) → α //
      ∀ a, occurrenceCount z a = occurrenceCount x a } ≃
      { z : Fin N → α // z ∈ fiber } :=
    { toFun := fun ⟨z, hz⟩ => ⟨z ∘ Fin.cast hsum.symm, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        funext fun a => (occurrenceCount_comp_cast hsum.symm z a).trans (hz a)⟩⟩
      invFun := fun ⟨z, hz⟩ => ⟨z ∘ Fin.cast hsum, fun a =>
        (occurrenceCount_comp_cast hsum z a).trans
          (congrFun (Finset.mem_filter.1 hz).2 a)⟩
      left_inv := fun ⟨z, _⟩ => Subtype.ext (funext fun i => by simp)
      right_inv := fun ⟨z, _⟩ => Subtype.ext (funext fun i => by simp) }
  unfold samplePrefix
  simp only [hk_le, ↓reduceDIte]
  rw [PMF.map_apply, tsum_fintype]
  refine (Fintype.sum_equiv heq_sub _
    (fun z : { z : Fin N → α // z ∈ fiber } =>
      if y = take z.val then (Fintype.card { z : Fin N → α // z ∈ fiber } : ℝ≥0∞)⁻¹ else 0)
    fun z => ?_).trans ?_
  · simp only [Option.some.injEq, uniformOfFintype_apply, Fintype.card_congr heq_sub]
    have htake : (fun i : Fin k' => z.val ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩) =
        take (heq_sub z).val := by
      funext i
      dsimp only [take, heq_sub, Function.comp]
      congr 1
    rw [htake]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, div_eq_mul_inv, Fintype.card_coe]
    congr 2
    refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
    · intro z hz
      exact Finset.mem_filter.2 ⟨z.property, (Finset.mem_filter.1 hz).2.symm⟩
    · intro z₁ _ z₂ _ hEq
      exact Subtype.ext hEq
    · intro z hz
      obtain ⟨hzf, hzy⟩ := Finset.mem_filter.1 hz
      exact ⟨⟨z, hzf⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hzy.symm⟩, rfl⟩

private theorem samplePrefix_none_of_le {α : Type*} [Fintype α] [DecidableEq α]
    {k' : ℕ} {c : α → ℕ} (hk : k' ≤ ∑ a, c a) :
    samplePrefix k' c none = 0 := by
  unfold samplePrefix
  simp only [hk, ↓reduceDIte]
  rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
  intro z
  simp

/-- Unwrapping the empirical histogram of `N ≥ k'` i.i.d. samples recovers `k'` exact i.i.d.
samples. -/
theorem iid_map_occurrenceCount_bind_samplePrefix_of_le {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) {N k' : ℕ} (h : k' ≤ N) :
    ((iid p N).map (fun x => occurrenceCount x)).bind (samplePrefix k') =
      (iid p k').map Option.some := by
  rw [PMF.bind_map]
  ext o
  cases o with
  | none =>
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun _ => by simp),
      PMF.bind_apply, tsum_eq_zero_iff.mpr]
    intro x
    dsimp only [Function.comp]
    rw [samplePrefix_none_of_le ((sum_occurrenceCount x).symm ▸ h), mul_zero]
  | some y =>
    have hRHS : ((iid p k').map Option.some) (some y) = iid p k' y := by
      simp [PMF.map_apply]
    rw [hRHS, ← iid_map_take h p, PMF.map_apply, tsum_fintype, PMF.bind_apply, tsum_fintype]
    let take (x : Fin N → α) : Fin k' → α := fun i => x ⟨i.val, lt_of_lt_of_le i.isLt h⟩
    let fiber (x : Fin N → α) : Finset (Fin N → α) :=
      Finset.univ.filter fun z => occurrenceCount z = occurrenceCount x
    have hiid_fiber : ∀ x z : Fin N → α, z ∈ fiber x → iid p N x = iid p N z := fun x z hz => by
      rw [iid_apply_eq_prod_pow, iid_apply_eq_prod_pow, (Finset.mem_filter.1 hz).2]
    have hfiber_pos : ∀ x : Fin N → α, ((fiber x).card : ℝ≥0∞) ≠ 0 := fun x => by
      have hmem : x ∈ fiber x := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      exact Nat.cast_ne_zero.mpr (Finset.card_pos.2 ⟨x, hmem⟩).ne'
    have hstep : ∀ x : Fin N → α,
        iid p N x * samplePrefix k' (occurrenceCount x) (some y) =
          ∑ z : Fin N → α,
            if z ∈ fiber x ∧ take z = y then iid p N z / ((fiber z).card : ℝ≥0∞) else 0 := by
      intro x
      rw [samplePrefix_occurrenceCount_some_eq h x y]
      have hconst : ∀ z ∈ (fiber x).filter fun z => take z = y,
          iid p N z / ((fiber z).card : ℝ≥0∞) = iid p N x / ((fiber x).card : ℝ≥0∞) := by
        intro z hz
        have hzf : z ∈ fiber x := (Finset.mem_filter.1 hz).1
        have hfeq : fiber z = fiber x := by
          ext u
          simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,
            (Finset.mem_filter.1 hzf).2]
        rw [← hiid_fiber x z hzf, hfeq]
      have hfilt : (Finset.univ.filter fun z : Fin N → α => z ∈ fiber x ∧ take z = y) =
          (fiber x).filter fun z => take z = y := by
        ext z
        simp
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_congr rfl hconst,
        Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, div_eq_mul_inv]
      ring
    dsimp only [Function.comp]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with hzy
    · have htake : take z = y := hzy.symm
      simp only [htake, and_true]
      have hfilt : (Finset.univ.filter fun x : Fin N → α => z ∈ fiber x) = fiber z := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber, eq_comm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_div_cancel (hfiber_pos z) (ENNReal.natCast_ne_top _)]
    · have hne : take z ≠ y := fun hEq => hzy hEq.symm
      exact Finset.sum_eq_zero fun x _ => by simp [hne]

/-- When fewer than `k'` samples are drawn, `samplePrefix k'` always returns `none`. -/
theorem iid_map_occurrenceCount_bind_samplePrefix_of_lt {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) {N k' : ℕ} (h : N < k') :
    ((iid p N).map (fun x => occurrenceCount x)).bind (samplePrefix k') = PMF.pure none := by
  rw [PMF.bind_map]
  have hpt : ∀ x : Fin N → α, samplePrefix k' (occurrenceCount x) = PMF.pure none := fun x => by
    have hnot : ¬ k' ≤ ∑ a, occurrenceCount x a := by
      rw [sum_occurrenceCount]
      omega
    unfold samplePrefix
    simp only [hnot, ↓reduceDIte]
  change (iid p N).bind (fun x => samplePrefix k' (occurrenceCount x)) = PMF.pure none
  simp_rw [hpt]
  exact PMF.bind_const _ _

/-- Histogram-level randomized decision rule induced by a fixed-sample `k'`-closeness tester `T`.
It unwraps `k'` prefix samples from each histogram when both have total count `≥ k'` and runs `T`,
returning `false` otherwise. -/
noncomputable def poissonClosenessRule {α : Type*} [Fintype α] [DecidableEq α] {k' : ℕ}
    (T : (Fin k' → α) → (Fin k' → α) → PMF Bool) (c₁ c₂ : α → ℕ) : PMF Bool :=
  (samplePrefix k' c₁).bind fun ox =>
    (samplePrefix k' c₂).bind fun oy =>
      match ox, oy with
      | some x, some y => T x y
      | _, _ => PMF.pure false

private theorem summable_poissonPMF_ite (r : ℝ) (hr : 0 ≤ r) (P : ℕ → Prop) [DecidablePred P] :
    Summable fun N : ℕ => if P N then (poissonPMF r hr N).toReal else 0 := by
  refine (summable_toReal (poissonPMF r hr)).of_nonneg_of_le (fun _ => ?_) (fun _ => ?_)
  · split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact ENNReal.toReal_nonneg

private theorem tsum_poissonPMF_ge_eq (r : ℝ) (hr : 0 ≤ r) (k' : ℕ) :
    ∑' N : ℕ, (if k' ≤ N then (poissonPMF r hr N).toReal else 0) =
      1 - ∑ n ∈ Finset.range k', (poissonPMF r hr n).toReal := by
  have hadd := (summable_poissonPMF_ite r hr (· < k')).tsum_add
    (summable_poissonPMF_ite r hr (k' ≤ ·))
  have hpt : (fun N : ℕ => (if N < k' then (poissonPMF r hr N).toReal else 0) +
      (if k' ≤ N then (poissonPMF r hr N).toReal else 0)) =
      fun N => (poissonPMF r hr N).toReal := by
    funext N
    by_cases hN : N < k'
    · simp [hN, Nat.not_le.2 hN]
    · simp [hN, Nat.le_of_not_lt hN]
  have hfin : ∑' N : ℕ, (if N < k' then (poissonPMF r hr N).toReal else 0) =
      ∑ n ∈ Finset.range k', (poissonPMF r hr n).toReal := by
    rw [tsum_eq_sum (s := Finset.range k')]
    · exact Finset.sum_congr rfl fun n hn => by simp [Finset.mem_range.1 hn]
    · intro n hn
      rw [Finset.mem_range] at hn
      simp [hn]
  rw [hpt, hfin, tsum_toReal] at hadd
  linarith

private theorem poissonHist_bind_samplePrefix_apply {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hS : 0 < ∑ a, w a) (k : ℝ) (hk : 0 ≤ k) (k' : ℕ) :
    let P := (poissonHist w hw k hk).bind (samplePrefix k')
    (∀ x : Fin k' → α,
      (P (some x)).toReal =
        (1 - ∑ n ∈ Finset.range k',
          (poissonPMF (k * ∑ a, w a) (mul_nonneg hk hS.le) n).toReal) *
          (iid (normWeightPMF w hw hS) k' x).toReal) ∧
    (P none).toReal =
      ∑ n ∈ Finset.range k', (poissonPMF (k * ∑ a, w a) (mul_nonneg hk hS.le) n).toReal := by
  set r : ℝ := k * ∑ a, w a
  have hr : 0 ≤ r := mul_nonneg hk hS.le
  set p := normWeightPMF w hw hS
  have hPeq : (poissonHist w hw k hk).bind (samplePrefix k') =
      (poissonPMF r hr).bind fun N =>
        if k' ≤ N then (iid p k').map Option.some else PMF.pure none := by
    rw [poissonHist_eq_bind_iid w hw hS k hk, PMF.bind_bind]
    congr 1 with N : 1
    split_ifs with h
    · exact iid_map_occurrenceCount_bind_samplePrefix_of_le p h
    · exact iid_map_occurrenceCount_bind_samplePrefix_of_lt p (Nat.lt_of_not_ge h)
  constructor
  · intro x
    rw [hPeq, bind_apply_toReal_tsum]
    have hpt : (fun N : ℕ => (poissonPMF r hr N).toReal *
        ((if k' ≤ N then (iid p k').map Option.some else PMF.pure none) (some x)).toReal) =
        fun N => (if k' ≤ N then (poissonPMF r hr N).toReal else 0) * (iid p k' x).toReal := by
      funext N
      split_ifs with hN
      · simp [PMF.map_apply]
      · simp
    rw [hpt, tsum_mul_right, tsum_poissonPMF_ge_eq]
  · rw [hPeq, bind_apply_toReal_tsum]
    have hpt : (fun N : ℕ => (poissonPMF r hr N).toReal *
        ((if k' ≤ N then (iid p k').map Option.some else PMF.pure none) none).toReal) =
        fun N => if N < k' then (poissonPMF r hr N).toReal else 0 := by
      funext N
      by_cases hN : N < k'
      · simp [hN, Nat.not_le.2 hN]
      · simp [hN, Nat.le_of_not_lt hN, PMF.map_apply]
    rw [hpt, tsum_eq_sum (s := Finset.range k')]
    · exact Finset.sum_congr rfl fun n hn => by
        simp only [Finset.mem_range.1 hn, ↓reduceIte]
        rfl
    · intro n hn
      rw [Finset.mem_range] at hn
      simp [hn]

private theorem poissonClosenessRule_bind_apply_toReal {α : Type*} [Fintype α] [DecidableEq α]
    {k' : ℕ} (T : (Fin k' → α) → (Fin k' → α) → PMF Bool)
    (w₁ w₂ : α → ℝ) (hw₁ : ∀ a, 0 ≤ w₁ a) (hw₂ : ∀ a, 0 ≤ w₂ a)
    (hS₁ : 0 < ∑ a, w₁ a) (hS₂ : 0 < ∑ a, w₂ a) {k : ℝ} (hk : 0 ≤ k) :
    (((poissonHist w₁ hw₁ k hk).bind fun c₁ =>
        (poissonHist w₂ hw₂ k hk).bind fun c₂ =>
          poissonClosenessRule T c₁ c₂) true).toReal =
      (1 - ∑ n ∈ Finset.range k', (poissonPMF (k * ∑ a, w₁ a) (mul_nonneg hk hS₁.le) n).toReal) *
      (1 - ∑ n ∈ Finset.range k', (poissonPMF (k * ∑ a, w₂ a) (mul_nonneg hk hS₂.le) n).toReal) *
        acceptProb₂ T (normWeightPMF w₁ hw₁ hS₁) (normWeightPMF w₂ hw₂ hS₂) := by
  set P₁ := (poissonHist w₁ hw₁ k hk).bind (samplePrefix k')
  set P₂ := (poissonHist w₂ hw₂ k hk).bind (samplePrefix k')
  have hbind : ((poissonHist w₁ hw₁ k hk).bind fun c₁ =>
      (poissonHist w₂ hw₂ k hk).bind fun c₂ => poissonClosenessRule T c₁ c₂) =
      P₁.bind fun ox => P₂.bind fun oy => match ox, oy with
        | some x, some y => T x y
        | _, _ => PMF.pure false := by
    simp only [poissonClosenessRule, P₁, P₂, PMF.bind_bind]
    congr 1 with c₁ : 1
    rw [PMF.bind_comm]
  rw [hbind, bind_apply_toReal, Fintype.sum_option]
  have hnone_top : (P₂.bind (fun oy => match (none : Option (Fin k' → α)), oy with
        | some x, some y => T x y
        | _, _ => PMF.pure false) true).toReal = 0 := by
    rw [bind_apply_toReal]
    refine Finset.sum_eq_zero fun oy _ => ?_
    cases oy <;> simp
  have hsome_inner : ∀ x : Fin k' → α,
      (P₂.bind (fun oy => match some x, oy with
        | some x, some y => T x y
        | _, _ => PMF.pure false) true).toReal =
      ∑ y : Fin k' → α, (P₂ (some y)).toReal * (T x y true).toReal := fun x => by
    rw [bind_apply_toReal, Fintype.sum_option]
    simp
  rw [hnone_top, mul_zero, zero_add]
  simp_rw [hsome_inner]
  have hP₁ := (poissonHist_bind_samplePrefix_apply w₁ hw₁ hS₁ k hk k').1
  have hP₂ := (poissonHist_bind_samplePrefix_apply w₂ hw₂ hS₂ k hk k').1
  rw [acceptProb₂_eq_sum]
  set q₁ := ∑ n ∈ Finset.range k',
    (poissonPMF (k * ∑ a, w₁ a) (mul_nonneg hk hS₁.le) n).toReal
  set q₂ := ∑ n ∈ Finset.range k',
    (poissonPMF (k * ∑ a, w₂ a) (mul_nonneg hk hS₂.le) n).toReal
  have hpt : ∀ x : Fin k' → α,
      (P₁ (some x)).toReal * ∑ y : Fin k' → α, (P₂ (some y)).toReal * (T x y true).toReal =
        (1 - q₁) * (1 - q₂) * ∑ y : Fin k' → α,
          (iid (normWeightPMF w₁ hw₁ hS₁) k' x).toReal *
            (iid (normWeightPMF w₂ hw₂ hS₂) k' y).toReal * (T x y true).toReal := fun x => by
    rw [hP₁ x, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hP₂ y]
    ring
  simp_rw [hpt, ← Finset.mul_sum]

/-- **Poissonized coupling bound for closeness testers**: running `poissonClosenessRule T` on
independent `poissonHist` histograms of `(w₁, w₂)` at rate `k` agrees with `acceptProb₂ T` on the
normalized distributions `(normWeightPMF w₁, normWeightPMF w₂)` up to the Chebyshev lower-tail
failure probability `4 / (k * ∑ w₁) + 4 / (k * ∑ w₂)`. -/
theorem abs_poissonClosenessRule_sub_acceptProb₂_le {α : Type*} [Fintype α] [DecidableEq α]
    {k' : ℕ} (T : (Fin k' → α) → (Fin k' → α) → PMF Bool)
    (w₁ w₂ : α → ℝ) (hw₁ : ∀ a, 0 ≤ w₁ a) (hw₂ : ∀ a, 0 ≤ w₂ a)
    (hS₁ : 0 < ∑ a, w₁ a) (hS₂ : 0 < ∑ a, w₂ a)
    {k : ℝ} (hk : 0 < k)
    (hk₁ : (k' : ℝ) ≤ k * (∑ a, w₁ a) / 2) (hk₂ : (k' : ℝ) ≤ k * (∑ a, w₂ a) / 2) :
    |(((poissonHist w₁ hw₁ k hk.le).bind fun c₁ =>
        (poissonHist w₂ hw₂ k hk.le).bind fun c₂ =>
          poissonClosenessRule T c₁ c₂) true).toReal -
      acceptProb₂ T (normWeightPMF w₁ hw₁ hS₁) (normWeightPMF w₂ hw₂ hS₂)| ≤
      4 / (k * ∑ a, w₁ a) + 4 / (k * ∑ a, w₂ a) := by
  rw [poissonClosenessRule_bind_apply_toReal T w₁ w₂ hw₁ hw₂ hS₁ hS₂ hk.le]
  set q₁ := ∑ n ∈ Finset.range k',
    (poissonPMF (k * ∑ a, w₁ a) (mul_nonneg hk.le hS₁.le) n).toReal
  set q₂ := ∑ n ∈ Finset.range k',
    (poissonPMF (k * ∑ a, w₂ a) (mul_nonneg hk.le hS₂.le) n).toReal
  have hq₁_nn : 0 ≤ q₁ := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hq₂_nn : 0 ≤ q₂ := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hq₁_le1 : q₁ ≤ 1 := sum_range_poissonPMF_le_one _ _ k'
  have hq₂_le1 : q₂ ≤ 1 := sum_range_poissonPMF_le_one _ _ k'
  have hq₁_tail : q₁ ≤ 4 / (k * ∑ a, w₁ a) :=
    sum_range_poissonPMF_le_four_div (mul_pos hk hS₁) (by linarith)
  have hq₂_tail : q₂ ≤ 4 / (k * ∑ a, w₂ a) :=
    sum_range_poissonPMF_le_four_div (mul_pos hk hS₂) (by linarith)
  have hacc0 : 0 ≤ acceptProb₂ T (normWeightPMF w₁ hw₁ hS₁) (normWeightPMF w₂ hw₂ hS₂) :=
    acceptProb₂_nonneg _ _ _
  have hacc1 : acceptProb₂ T (normWeightPMF w₁ hw₁ hS₁) (normWeightPMF w₂ hw₂ hS₂) ≤ 1 :=
    acceptProb₂_le_one _ _ _
  have hprod_le : (1 - q₁) * (1 - q₂) ≤ 1 := by nlinarith
  have hprod_ge : 1 - (q₁ + q₂) ≤ (1 - q₁) * (1 - q₂) := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- Equivalence reorganizing a pair of histograms on `Fin m × Bool` into per-pair 4-tuples of
counts `Fin m → (ℕ × ℕ) × (ℕ × ℕ)`. -/
@[expose] def pairHistEquiv (m : ℕ) :
    ((Fin m × Bool → ℕ) × (Fin m × Bool → ℕ)) ≃ (Fin m → (ℕ × ℕ) × (ℕ × ℕ)) where
  toFun
    | (c₁, c₂) => fun j => ((c₁ (j, false), c₁ (j, true)), (c₂ (j, false), c₂ (j, true)))
  invFun h :=
    (fun ⟨j, b⟩ => match h j with | ((x₀, x₁), _) => if b then x₁ else x₀,
     fun ⟨j, b⟩ => match h j with | (_, (y₀, y₁)) => if b then y₁ else y₀)
  left_inv
    | (c₁, c₂) => by ext ⟨j, b⟩ <;> cases b <;> rfl
  right_inv h := by
    funext j
    rfl

private theorem bind_quad_apply {α β γ δ : Type*}
    (p₁ : PMF α) (p₂ : PMF β) (p₃ : PMF γ) (p₄ : PMF δ) (a : α) (b : β) (c : γ) (d : δ) :
    (p₁.bind fun x₀ => p₂.bind fun x₁ => p₃.bind fun y₀ => p₄.map fun y₁ => ((x₀, x₁), (y₀, y₁)))
        ((a, b), (c, d)) =
      p₁ a * p₂ b * p₃ c * p₄ d := by
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.bind_apply, tsum_eq_single b]
    · rw [PMF.bind_apply, tsum_eq_single c]
      · rw [PMF.map_apply, tsum_eq_single d]
        · simp [mul_assoc]
        · intro y₁ hy₁
          simp [Prod.ext_iff, Ne.symm hy₁]
      · intro y₀ hy₀
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
        intro y₁
        simp [Prod.ext_iff, Ne.symm hy₀]
    · intro x₁ hx₁
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro y₀
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro y₁
      simp [Prod.ext_iff, Ne.symm hx₁]
  · intro x₀ hx₀
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro x₁
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro y₀
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro y₁
    simp [Prod.ext_iff, Ne.symm hx₀]

/-- Paired independent `poissonHist` laws on `Fin m × Bool` factor through `pairHistEquiv m` into
an independent `piFin` product over `Fin m`. -/
theorem poissonHist_pair_map_equiv {m : ℕ}
    (w₁ w₂ : Fin m × Bool → ℝ) (hw₁ : ∀ a, 0 ≤ w₁ a) (hw₂ : ∀ a, 0 ≤ w₂ a)
    (k : ℝ) (hk : 0 ≤ k) :
    ((poissonHist w₁ hw₁ k hk).bind fun c₁ =>
      (poissonHist w₂ hw₂ k hk).map fun c₂ => pairHistEquiv m (c₁, c₂)) =
    piFin fun j : Fin m =>
      (poissonPMF (k * w₁ (j, false)) (mul_nonneg hk (hw₁ _))).bind fun x₀ =>
      (poissonPMF (k * w₁ (j, true)) (mul_nonneg hk (hw₁ _))).bind fun x₁ =>
      (poissonPMF (k * w₂ (j, false)) (mul_nonneg hk (hw₂ _))).bind fun y₀ =>
      (poissonPMF (k * w₂ (j, true)) (mul_nonneg hk (hw₂ _))).map fun y₁ =>
        ((x₀, x₁), (y₀, y₁)) := by
  ext h
  set c₁ := ((pairHistEquiv m).symm h).1
  set c₂ := ((pairHistEquiv m).symm h).2
  have hLHS : ((poissonHist w₁ hw₁ k hk).bind fun d₁ =>
      (poissonHist w₂ hw₂ k hk).map fun d₂ => pairHistEquiv m (d₁, d₂)) h =
      poissonHist w₁ hw₁ k hk c₁ * poissonHist w₂ hw₂ k hk c₂ := by
    rw [PMF.bind_apply, tsum_eq_single c₁]
    · rw [PMF.map_apply, tsum_eq_single c₂]
      · simp [c₁, c₂]
      · intro d₂ hd₂
        simp only [ite_eq_right_iff]
        intro hEq
        have := congrArg (pairHistEquiv m).symm hEq
        simp only [Equiv.symm_apply_apply] at this
        exact absurd (congrArg Prod.snd this.symm) hd₂
    · intro d₁ hd₁
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro d₂
      simp only [ite_eq_right_iff]
      intro hEq
      have := congrArg (pairHistEquiv m).symm hEq
      simp only [Equiv.symm_apply_apply] at this
      exact absurd (congrArg Prod.fst this.symm) hd₁
  rw [hLHS, poissonHist_apply, poissonHist_apply, Fintype.prod_prod_type, Fintype.prod_prod_type,
    piFin_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool, Fintype.prod_bool]
  rcases hj : h j with ⟨⟨a₀, a₁⟩, ⟨b₀, b₁⟩⟩
  rw [bind_quad_apply]
  have hc₁ : c₁ (j, true) = a₁ ∧ c₁ (j, false) = a₀ := by
    simp [c₁, pairHistEquiv, hj]
  have hc₂ : c₂ (j, true) = b₁ ∧ c₂ (j, false) = b₀ := by
    simp [c₂, pairHistEquiv, hj]
  rw [hc₁.1, hc₁.2, hc₂.1, hc₂.2]
  ring

end Poissonization

/-! ### Section 4: Countable-type Hellinger/χ² product and distinguishing bounds -/

section CountableHellinger

/-- Tensorization of the Bhattacharyya coefficient over `piFin` on an arbitrary (possibly infinite)
coordinate type `α`. -/
theorem bhattacharyya_piFin {α : Type*} :
    ∀ {m : ℕ} (p q : Fin m → PMF α),
      bhattacharyya (piFin p) (piFin q) = ∏ i, bhattacharyya (p i) (q i)
  | 0, _, _ => by
    rw [Fin.prod_univ_zero, bhattacharyya_eq_tsum, tsum_eq_single Fin.elim0]
    · simp [piFin]
    · intro x hx
      exact absurd (Subsingleton.elim x Fin.elim0) hx
  | m + 1, p, q => by
    rw [Fin.prod_univ_succ, ← bhattacharyya_piFin (fun j => p j.succ) (fun j => q j.succ),
      bhattacharyya_eq_tsum, bhattacharyya_eq_tsum, bhattacharyya_eq_tsum]
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => α).tsum_eq]
    have hpt : ∀ x : α × (Fin m → α),
        Real.sqrt (((piFin p (Fin.cons x.1 x.2)).toReal) * ((piFin q (Fin.cons x.1 x.2)).toReal)) =
          Real.sqrt ((p 0 x.1).toReal * (q 0 x.1).toReal) *
            Real.sqrt (((piFin (fun j => p j.succ) x.2).toReal) *
              ((piFin (fun j => q j.succ) x.2).toReal)) := fun ⟨a, v⟩ => by
      simp only [piFin_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ENNReal.toReal_mul]
      rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      congr 1
      ring
    have hprod_sum : Summable fun x : α × (Fin m → α) =>
        Real.sqrt ((p 0 x.1).toReal * (q 0 x.1).toReal) *
          Real.sqrt (((piFin (fun j => p j.succ) x.2).toReal) *
            ((piFin (fun j => q j.succ) x.2).toReal)) := by
      have h0 := (summable_sqrt_toReal_mul (piFin p) (piFin q)).comp_injective
        (Fin.consEquiv fun _ : Fin (m + 1) => α).injective
      simpa only [Function.comp_def, Fin.consEquiv_apply, hpt] using h0
    simp_rw [Fin.consEquiv_apply, hpt]
    exact (Summable.tsum_mul_tsum (summable_sqrt_toReal_mul (p 0) (q 0))
      (summable_sqrt_toReal_mul (piFin fun j => p j.succ) (piFin fun j => q j.succ))
      hprod_sum).symm

/-- Subadditivity of squared Hellinger distance over `piFin` on an arbitrary (possibly infinite)
coordinate type `α`. -/
theorem hellingerSq_piFin_le_sum {α : Type*} :
    ∀ {m : ℕ} (p q : Fin m → PMF α),
      hellingerSq (piFin p) (piFin q) ≤ ∑ i, hellingerSq (p i) (q i)
  | 0, _, _ => by
    simp [hellingerSq_eq_one_sub_bhattacharyya, bhattacharyya_piFin]
  | m + 1, p, q => by
    have hih := hellingerSq_piFin_le_sum (fun j : Fin m => p j.succ) (fun j => q j.succ)
    simp_rw [hellingerSq_eq_one_sub_bhattacharyya] at hih ⊢
    rw [bhattacharyya_piFin, Fin.prod_univ_succ, Fin.sum_univ_succ, ← bhattacharyya_piFin]
    have h0 := bhattacharyya_nonneg (p 0) (q 0)
    have h1 := bhattacharyya_le_one (p 0) (q 0)
    have ht0 := bhattacharyya_nonneg (piFin fun j => p j.succ) (piFin fun j => q j.succ)
    have ht1 := bhattacharyya_le_one (piFin fun j => p j.succ) (piFin fun j => q j.succ)
    nlinarith

private theorem tsum_abs_toReal_sub_le_two_mul_sqrt_two_mul_hellingerSq {α : Type*}
    (p q : PMF α) :
    ∑' a, |(p a).toReal - (q a).toReal| ≤ 2 * Real.sqrt (2 * hellingerSq p q) := by
  have hs_abs : Summable fun a => |(p a).toReal - (q a).toReal| :=
    ((summable_toReal p).add (summable_toReal q)).of_nonneg_of_le (fun _ => abs_nonneg _) fun a =>
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg ENNReal.toReal_nonneg])
  have hsum_sq : Summable fun a => (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2 :=
    (((summable_toReal p).add (summable_toReal q)).mul_left 2).of_nonneg_of_le
      (fun _ => sq_nonneg _) fun a => by
        nlinarith [sq_nonneg (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal),
          Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := p a)),
          Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := q a))]
  refine hs_abs.tsum_le_of_sum_le fun s => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun a => |Real.sqrt (p a).toReal - Real.sqrt (q a).toReal|)
    (fun a => Real.sqrt (p a).toReal + Real.sqrt (q a).toReal)
  have hpt_abs : ∀ a, |(p a).toReal - (q a).toReal| =
      |Real.sqrt (p a).toReal - Real.sqrt (q a).toReal| *
        (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal) := fun a => by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul,
      mul_comm, ← sq_sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg,
      Real.sq_sqrt ENNReal.toReal_nonneg]
  have hfac1 : ∑ a ∈ s, |Real.sqrt (p a).toReal - Real.sqrt (q a).toReal| ^ 2 ≤
      2 * hellingerSq p q := by
    simp_rw [sq_abs]
    have hts := hsum_sq.sum_le_tsum s (fun _ _ => sq_nonneg _)
    rw [hellingerSq_eq_tsum]
    linarith
  have hfac2 : ∑ a ∈ s, (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal) ^ 2 ≤ 4 := by
    have hpt2 : ∀ a, (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal) ^ 2 ≤
        2 * ((p a).toReal + (q a).toReal) := fun a => by
      nlinarith [sq_nonneg (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal),
        Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := p a)),
        Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := q a))]
    calc ∑ a ∈ s, (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal) ^ 2
        ≤ ∑ a ∈ s, 2 * ((p a).toReal + (q a).toReal) := Finset.sum_le_sum fun a _ => hpt2 a
      _ = 2 * ((∑ a ∈ s, (p a).toReal) + ∑ a ∈ s, (q a).toReal) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * (1 + 1) := by
          gcongr
          · exact (summable_toReal p).sum_le_tsum s (fun _ _ => ENNReal.toReal_nonneg) |>.trans_eq
              (tsum_toReal p)
          · exact (summable_toReal q).sum_le_tsum s (fun _ _ => ENNReal.toReal_nonneg) |>.trans_eq
              (tsum_toReal q)
      _ = 4 := by norm_num
  simp_rw [← hpt_abs] at hcs
  have hsq_le : (∑ a ∈ s, |(p a).toReal - (q a).toReal|) ^ 2 ≤
      (2 * Real.sqrt (2 * hellingerSq p q)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (hellingerSq_nonneg p q))]
    have h1nn : 0 ≤ ∑ a ∈ s, |Real.sqrt (p a).toReal - Real.sqrt (q a).toReal| ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2nn : 0 ≤ ∑ a ∈ s, (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- Distinguishing advantage of any randomized kernel `K` on an arbitrary (possibly infinite)
input type `α` is bounded by `√(2 * hellingerSq p q)`. -/
theorem abs_bind_apply_toReal_sub_le_sqrt_two_mul_hellingerSq {α β : Type*}
    (p q : PMF α) (K : α → PMF β) (b : β) :
    |(p.bind K b).toReal - (q.bind K b).toReal| ≤ Real.sqrt (2 * hellingerSq p q) := by
  let score : α → ℝ := fun a => (K a b).toReal - 1 / 2
  have hscore : ∀ a, |score a| ≤ 1 / 2 := fun a => by
    dsimp only [score]
    rw [abs_le]
    constructor <;> linarith [ENNReal.toReal_nonneg (a := K a b), toReal_apply_le_one (K a) b]
  have hmean : ∀ r : PMF α,
      ∑' a, (r a).toReal * score a = (r.bind K b).toReal - 1 / 2 := fun r => by
    have hsK : Summable fun a => (r a).toReal * (K a b).toReal :=
      (summable_toReal r).of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg) (fun a => by
          simpa using mul_le_mul_of_nonneg_left (toReal_apply_le_one (K a) b)
            ENNReal.toReal_nonneg)
    have hsH : Summable fun a => (r a).toReal * (1 / 2 : ℝ) := (summable_toReal r).mul_right _
    have hsub := hsK.tsum_sub hsH
    simp only [mul_sub, score] at hsub ⊢
    rw [hsub, bind_apply_toReal_tsum, tsum_mul_right, tsum_toReal, one_mul]
  have hs_score : ∀ r : PMF α, Summable fun a => (r a).toReal * score a := fun r =>
    Summable.of_norm_bounded ((summable_toReal r).mul_right (1 / 2)) fun a => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hscore a) ENNReal.toReal_nonneg
  have hdiff : (p.bind K b).toReal - (q.bind K b).toReal =
      ∑' a, ((p a).toReal - (q a).toReal) * score a := by
    have h1 := (hs_score p).tsum_sub (hs_score q)
    rw [hmean p, hmean q] at h1
    simp_rw [← sub_mul] at h1
    linarith
  have hs_abs : Summable fun a => |(p a).toReal - (q a).toReal| :=
    ((summable_toReal p).add (summable_toReal q)).of_nonneg_of_le (fun _ => abs_nonneg _) fun a =>
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg ENNReal.toReal_nonneg])
  have hstep1 : |(p.bind K b).toReal - (q.bind K b).toReal| ≤
      (1 / 2 : ℝ) * ∑' a, |(p a).toReal - (q a).toReal| := by
    rw [hdiff, ← tsum_mul_left]
    have hs_prod : Summable fun a => ((p a).toReal - (q a).toReal) * score a := by
      simpa only [sub_mul] using (hs_score p).sub (hs_score q)
    calc |∑' a, ((p a).toReal - (q a).toReal) * score a|
        ≤ ∑' a, |((p a).toReal - (q a).toReal) * score a| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_prod.norm
      _ ≤ ∑' a, (1 / 2 : ℝ) * |(p a).toReal - (q a).toReal| :=
          hs_prod.abs.tsum_le_tsum (fun a => by
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hscore a) (abs_nonneg _))
            (hs_abs.mul_left _)
  linarith [tsum_abs_toReal_sub_le_two_mul_sqrt_two_mul_hellingerSq p q]

/-- Pointwise χ² upper bound on squared Hellinger distance for arbitrary (possibly infinite) types:
`2 * hellingerSq p q ≤ ∑' a, ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal`. -/
theorem two_mul_hellingerSq_le_tsum_sq_div {α : Type*} (p q : PMF α)
    (hq : ∀ a, (p a).toReal ≠ 0 → 0 < (q a).toReal)
    (hsum : Summable fun a => ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal) :
    2 * hellingerSq p q ≤ ∑' a, ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal := by
  have hpt : ∀ a, (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2 ≤
      ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal := fun a => by
    by_cases hqa : (q a).toReal = 0
    · have hpa : (p a).toReal = 0 := by
        by_contra hne
        linarith [hq a hne]
      simp [hpa, hqa]
    · have hqpos : 0 < (q a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqa)
      rw [le_div_iff₀ hqpos]
      have hdiff : (p a).toReal - (q a).toReal =
          (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) *
            (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal) := by
        nlinarith [Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := p a)),
          Real.mul_self_sqrt hqpos.le]
      have hge : (q a).toReal ≤ (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (p a).toReal, Real.sqrt_nonneg (q a).toReal,
          Real.mul_self_sqrt hqpos.le]
      rw [hdiff, mul_pow]
      exact mul_le_mul_of_nonneg_left hge (sq_nonneg _)
  rw [hellingerSq_eq_tsum]
  have h2 : 2 * ((∑' a, (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2) / 2) =
      ∑' a, (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2 := by ring
  rw [h2]
  exact (hsum.of_nonneg_of_le (fun _ => sq_nonneg _) hpt).tsum_le_tsum hpt hsum

end CountableHellinger

end Cslib.DistributionTesting
