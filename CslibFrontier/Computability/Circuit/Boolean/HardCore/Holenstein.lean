/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.HardCore
public import CslibFrontier.Computability.Circuit.Boolean.HardCore.Set
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification
public import CslibFrontier.Computability.Circuit.Boolean.XorLemma
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Computability.Circuit.Boolean.AtLeast
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Holenstein's optimal-density hard-core lemma and smooth boosting

Formalizes Holenstein's optimal-density (`2δ` from `δ`-hardness, equivalently density `δ` from
`δ / 2`-hardness) hard-core lemma ([Holenstein2005], Lemma 2.1), proved through a non-uniform
round-count analysis of the smooth multiplicative-weights / Kullback–Leibler Bregman-projection
boosting of Barak, Hardt, and Kale (after [BarakHardtKale2009], Theorems 1.1 and 3.1, Lemma 3.1).

Compared to Impagliazzo's `O(1 / (ε² δ²))`-round boosting in
`CslibFrontier.Computability.Circuit.Boolean.HardCore`, maintaining distributions in the smooth
polytope `{ p | 0 ≤ p x ≤ 1 / (δ' 2 ^ n) ∧ ∑ x, p x = 1 }` via exact capped-scaling KL
projections `bregmanProject δ' w x = min (1 / (δ' 2 ^ n)) (c * w x)` yields:

1. **Exponentially fewer rounds (`O(log(1 / δ) / ε²)`):** `2 log(1 / (2 δ)) ≤ ε² T` suffices for
   a `2 δ`-dense hard-core measure (`exists_isHardCoreMeasure_two_mul`,
   `exists_isHardCoreMeasure_optimal`), cutting the boosting round complexity from `1 / (ε² δ²)` to
   `log(1 / δ) / ε²`.
2. **Factor-of-`2` optimal density:** a `δ`-hard function against circuits of size
   `T s + 2 + 2 T (T + 2)` yields a hard-core measure of density `2 δ` (`IsHardCoreMeasure`) and,
   via `CslibFrontier/Computability/Circuit/Boolean/HardCore/Set.lean`, a hard-core `Finset` of
   density `2 δ` (`exists_isHardCoreSet_two_mul`, `exists_isHardCoreSet_optimal`), as
   well as a `(1 - 2 δ) ^ k` Yao XOR lemma (`card_eq_xorPower_div_le_two_mul`).
3. **Explicit density-`2 δ` tightness:** for every circuit size `S`, every `0 < δ ≤ 1 / 2`, and
   every `δ' > 2 δ`, there is an explicit subcube-parity function (`subcubeParityWitness`) that is
   `δ`-hard against circuits of size `S` yet admits no hard-core measure or set of density `δ'` even
   against constant size-`1` circuits (`exists_hard_not_isHardCoreMeasure_gt_two_mul`).
4. **Non-uniform oracle-boosting round bound:** for an arbitrary map `next` returning a
   `(1 / 2 + ε)`-advantaged predictor on every `2 δ`-dense measure, the `T` round predictors
   `bregmanBoostPredictor` with `2 log(1 / (2 δ)) < ε² T` have a threshold combination agreeing
   with `f` on strictly more than a `1 - δ` fraction of the inputs
   (`bregmanBoostBestThreshold_agree_gt`), while their strict majority already beats `1 - 2 δ`
   (`bregmanBoost_strictMajority_agree_gt`).

## Scope

The boosting statements are information-theoretic, after [BarakHardtKale2009], Theorem 1.1: the
projections `bregmanProject` are exact and noncomputable (a `Classical.choose` root given by the
intermediate value theorem), `next` is an arbitrary function of the whole real-valued measure, and
`bregmanBoostBestThreshold` is a `Classical.choose` argmax that reads all of `f`. Nothing here is
stated about uniformity, oracle or sampling access, running time, success probability or
approximate projections, so the uniform hard-core lemma of [BarakHardtKale2009] is not
formalized here.

## Main definitions

* `Cslib.Circuits.Boolean.IsSmoothDist`: distributions bounded above by `1 / (δ' 2 ^ n)`.
* `Cslib.Circuits.Boolean.klDiv`: Kullback–Leibler divergence on `BitString n`.
* `Cslib.Circuits.Boolean.bregmanProject`: exact KL-Bregman projection onto `IsSmoothDist δ'`.
* `Cslib.Circuits.Boolean.bregmanBoostDist`, `Cslib.Circuits.Boolean.bregmanBoostMeasure`,
  `Cslib.Circuits.Boolean.bregmanBoostPredictor`: smooth multiplicative-weights distributions,
  `δ'`-dense measures, and predictors across boosting rounds.
* `Cslib.Circuits.Boolean.bregmanBoostBestThreshold`: best majority/threshold aggregation index.
* `Cslib.Circuits.Boolean.bregmanRounds`: explicit `⌈2 log(1 / δ) / ε²⌉ + 1` round count.
* `Cslib.Circuits.Boolean.subcubeParityWitness`: tightness witness achieving optimal `2 δ` cap.

## Main results

* `Cslib.Circuits.Boolean.klDiv_nonneg`, `Cslib.Circuits.Boolean.klDiv_pythagorean`:
  Gibbs' inequality and exact generalized Pythagorean inequality for `bregmanProject`.
* `Cslib.Circuits.Boolean.bregmanBoost_kl_regret`: `O(η T + log(1 / δ') / η)` KL regret bound.
* `Cslib.Circuits.Boolean.exists_isHardCoreMeasure_two_mul`,
  `Cslib.Circuits.Boolean.exists_isHardCoreMeasure_optimal`,
  `Cslib.Circuits.Boolean.exists_isHardCoreMeasure_optimal_log`:
  Holenstein's optimal-density `2 δ` / `δ`-from-`δ/2` hard-core measure theorems.
* `Cslib.Circuits.Boolean.exists_isHardCoreSet_two_mul`,
  `Cslib.Circuits.Boolean.exists_isHardCoreSet_optimal`,
  `Cslib.Circuits.Boolean.card_eq_xorPower_div_le_two_mul`:
  optimal-density hard-core sets and sharper `(1 - 2 δ) ^ k` Yao XOR amplification.
* `Cslib.Circuits.Boolean.bregmanBoost_strictMajority_agree_gt`,
  `Cslib.Circuits.Boolean.bregmanBoostBestThreshold_agree_gt`,
  `Cslib.Circuits.Boolean.exists_isHardCoreMeasure_or_bregmanBoost`:
  non-uniform round bounds for smooth oracle boosting.
* `Cslib.Circuits.Boolean.exists_hard_not_isHardCoreMeasure_gt_two_mul`,
  `Cslib.Circuits.Boolean.exists_hard_not_isHardCoreSet_gt_two_mul`:
  information-theoretic tightness of density `2 δ`.

## References

* [T. Holenstein, *Key Agreement from Weak Bit Agreement*, STOC 2005][Holenstein2005], Lemma 2.1
* [B. Barak, M. Hardt, S. Kale, *The Uniform Hardcore Lemma via Approximate Bregman Projections*,
  SODA 2009][BarakHardtKale2009], Theorems 1.1 and 3.1, Lemma 3.1
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Real

variable {n : ℕ}

/-! ### Smooth distributions and exact KL-Bregman projections -/

/-- A probability distribution `p` on `BitString n` is `δ'`-smooth when every input carries mass
at most `1 / (δ' 2 ^ n)`, matching a `δ'`-dense `[0, 1]`-valued measure `M = δ' 2 ^ n · p`
[BarakHardtKale2009]. -/
@[expose] def IsSmoothDist (δ' : ℝ) (p : BitString n → ℝ) : Prop :=
  (∀ x, 0 ≤ p x ∧ p x ≤ 1 / (δ' * 2 ^ n)) ∧ ∑ x, p x = 1

/-- The uniform distribution on `BitString n` is `δ'`-smooth whenever `0 < δ' ≤ 1`. -/
theorem isSmoothDist_uniform {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1) :
    IsSmoothDist (n := n) δ' fun _ => 1 / (2 ^ n : ℝ) := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨fun _ => ⟨by positivity, ?_⟩, ?_⟩
  · dsimp only
    rw [one_div, one_div, inv_le_inv₀ hN (mul_pos hδ0 hN)]
    exact mul_le_of_le_one_left hN.le hδ1
  · simp only [sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hN.ne']

/-- Every `[0, 1]`-valued measure of mass at least `δ' 2 ^ n` dominates a `δ'`-smooth distribution
by dividing `M` by its total mass. -/
theorem isSmoothDist_div_sum {δ' : ℝ} {M : BitString n → ℝ} (hδ0 : 0 < δ')
    (hM01 : ∀ x, M x ∈ Set.Icc (0 : ℝ) 1) (hMmass : δ' * 2 ^ n ≤ ∑ x, M x) :
    IsSmoothDist δ' fun x => M x / ∑ y, M y := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hS : 0 < ∑ y, M y := lt_of_lt_of_le (mul_pos hδ0 hN) hMmass
  refine ⟨fun x => ⟨div_nonneg (hM01 x).1 hS.le, ?_⟩, ?_⟩
  · calc M x / ∑ y, M y
        ≤ 1 / ∑ y, M y := div_le_div_of_nonneg_right (hM01 x).2 hS.le
      _ ≤ 1 / (δ' * 2 ^ n) := one_div_le_one_div_of_le (mul_pos hδ0 hN) hMmass
  · rw [← sum_div, div_self hS.ne']

/-- Kullback–Leibler divergence `KL(p ‖ q) = ∑ x, p x * log (p x / q x)` on `BitString n`,
taking `0 * log 0 = 0`. It is defined for arbitrary real-valued `p` and `q`, rather than through
Mathlib's measure-theoretic KL divergence, because the boosting analysis applies it to unnormalized
positive weight vectors (`klDiv_pythagorean`). Where `q x = 0 < p x` the term is the junk value
`p x * Real.log 0 = 0` rather than `+∞`; every result here assumes `q` strictly positive. -/
@[expose] noncomputable def klDiv (p q : BitString n → ℝ) : ℝ :=
  ∑ x, if p x = 0 then 0 else p x * Real.log (p x / q x)

/-- Gibbs' inequality: `0 ≤ klDiv p q` whenever `p` and `q` are probability distributions with `q`
strictly positive. -/
theorem klDiv_nonneg {p q : BitString n → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 < q x)
    (hpsum : ∑ x, p x = 1) (hqsum : ∑ x, q x = 1) : 0 ≤ klDiv p q := by
  have hterm (x : BitString n) :
      p x - q x ≤ if p x = 0 then 0 else p x * Real.log (p x / q x) := by
    split_ifs with hx
    · linarith [hq0 x]
    · have hpx : 0 < p x := lt_of_le_of_ne (hp0 x) (Ne.symm hx)
      have hlog : Real.log (q x / p x) ≤ q x / p x - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hq0 x) hpx)
      have hmul : p x * Real.log (q x / p x) ≤ p x * (q x / p x - 1) :=
        mul_le_mul_of_nonneg_left hlog hpx.le
      have hrw : p x * Real.log (q x / p x) = -(p x * Real.log (p x / q x)) := by
        rw [show q x / p x = (p x / q x)⁻¹ by rw [inv_div], Real.log_inv]
        ring
      have hsimp : p x * (q x / p x - 1) = q x - p x := by
        field_simp [hpx.ne']
      linarith
  have hsum : ∑ x, (p x - q x) ≤ klDiv p q := sum_le_sum fun x _ => hterm x
  rw [sum_sub_distrib, hpsum, hqsum, sub_self] at hsum
  exact hsum

/-- A `δ'`-smooth distribution has KL divergence at most `log (1 / δ')` from uniform. -/
theorem klDiv_uniform_le {δ' : ℝ} {p : BitString n → ℝ} (hδ0 : 0 < δ')
    (hp : IsSmoothDist (n := n) δ' p) :
    klDiv p (fun _ => 1 / (2 ^ n : ℝ)) ≤ Real.log (1 / δ') := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hterm (x : BitString n) :
      (if p x = 0 then 0 else p x * Real.log (p x / (1 / (2 ^ n : ℝ)))) ≤
        p x * Real.log (1 / δ') := by
    split_ifs with hx
    · simp [hx]
    · have hpx : 0 < p x := lt_of_le_of_ne (hp.1 x).1 (Ne.symm hx)
      have hratio : p x / (1 / (2 ^ n : ℝ)) ≤ 1 / δ' := by
        rw [div_eq_mul_inv, one_div, inv_inv]
        calc p x * 2 ^ n ≤ (1 / (δ' * 2 ^ n)) * 2 ^ n :=
              mul_le_mul_of_nonneg_right (hp.1 x).2 hN.le
          _ = 1 / δ' := by field_simp [hN.ne', hδ0.ne']
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (div_pos hpx (by positivity)) hratio) hpx.le
  calc klDiv p (fun _ => 1 / (2 ^ n : ℝ))
      ≤ ∑ x, p x * Real.log (1 / δ') := sum_le_sum fun x _ => hterm x
    _ = Real.log (1 / δ') := by rw [← sum_mul, hp.2, one_mul]

/-- Existence of the exact KL-Bregman projection scaling factor `c > 0` satisfying
`∑ x, min (1 / (δ' 2 ^ n)) (c * w x) = 1` for any `0 < δ' ≤ 1` and strictly positive `w`. -/
private theorem exists_bregmanScale {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) :
    ∃ c : ℝ, 0 < c ∧ ∑ x, min (1 / (δ' * 2 ^ n)) (c * w x) = 1 := by
  let C : ℝ := 1 / (δ' * 2 ^ n)
  have hC : 0 < C := by positivity
  have hNC : (1 : ℝ) ≤ (2 ^ n : ℝ) * C := by
    dsimp only [C]
    rw [← div_eq_mul_one_div, one_le_div (by positivity)]
    exact mul_le_of_le_one_left (by positivity) hδ1
  let wMin : ℝ := univ.inf' univ_nonempty w
  have hwMin_pos : 0 < wMin := (lt_inf'_iff univ_nonempty).mpr fun x _ => hw x
  let cMax : ℝ := C / wMin
  have hcMax : 0 ≤ cMax := div_nonneg hC.le hwMin_pos.le
  let Φ : ℝ → ℝ := fun c => ∑ x, min C (c * w x)
  have hΦ0 : Φ 0 = 0 := by
    simp only [Φ, zero_mul]
    exact sum_eq_zero fun _ _ => min_eq_right hC.le
  have hΦmax : 1 ≤ Φ cMax := by
    have hterm (x : BitString n) : min C (cMax * w x) = C := by
      refine min_eq_left ?_
      calc C = (C / wMin) * wMin := (div_mul_cancel₀ C hwMin_pos.ne').symm
        _ ≤ cMax * w x := mul_le_mul_of_nonneg_left (inf'_le w (mem_univ x)) hcMax
    simp only [Φ, hterm, sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    exact hNC
  have hcont : ContinuousOn Φ (Set.Icc 0 cMax) := by
    refine Continuous.continuousOn ?_
    have hsum : ∀ s : Finset (BitString n),
        Continuous (fun c : ℝ => ∑ x ∈ s, min C (c * w x)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert x s hx ih =>
        simp only [sum_insert hx]
        exact (continuous_const.min (continuous_id.mul continuous_const)).add ih
    exact hsum univ
  have hmem : (1 : ℝ) ∈ Set.Icc (Φ 0) (Φ cMax) := ⟨by linarith, hΦmax⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hcMax hcont hmem
  have hc_pos : 0 < c := by
    refine lt_of_le_of_ne hc_mem.1 ?_
    rintro rfl
    linarith [hΦ0, hc_eq]
  exact ⟨c, hc_pos, hc_eq⟩

private noncomputable def bregmanScale {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) : ℝ :=
  Classical.choose (exists_bregmanScale hδ0 hδ1 hw)

private theorem bregmanScale_pos {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) :
    0 < bregmanScale hδ0 hδ1 hw :=
  (Classical.choose_spec (exists_bregmanScale hδ0 hδ1 hw)).1

private theorem bregmanScale_sum {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) :
    ∑ x, min (1 / (δ' * 2 ^ n)) (bregmanScale hδ0 hδ1 hw * w x) = 1 :=
  (Classical.choose_spec (exists_bregmanScale hδ0 hδ1 hw)).2

/-- The exact Kullback–Leibler Bregman projection onto `IsSmoothDist δ'`, given by the unique
capped scaling `x ↦ min (1 / (δ' 2 ^ n)) (c * w x)` summing to `1` ([BarakHardtKale2009],
Lemma 3.1). Outside `0 < δ' ≤ 1` and strictly positive `w`, defaults to uniform. -/
noncomputable def bregmanProject (δ' : ℝ) (w : BitString n → ℝ) : BitString n → ℝ :=
  if h : 0 < δ' ∧ δ' ≤ 1 ∧ ∀ x, 0 < w x then
    let ⟨hδ0, hδ1, hw⟩ := h
    fun x => min (1 / (δ' * 2 ^ n)) (bregmanScale hδ0 hδ1 hw * w x)
  else
    fun _ => 1 / (2 ^ n : ℝ)

private theorem bregmanProject_eq {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) (x : BitString n) :
    bregmanProject δ' w x = min (1 / (δ' * 2 ^ n)) (bregmanScale hδ0 hδ1 hw * w x) := by
  have hcond : 0 < δ' ∧ δ' ≤ 1 ∧ ∀ y, 0 < w y := ⟨hδ0, hδ1, hw⟩
  dsimp only [bregmanProject]
  split_ifs
  rfl

/-- The Bregman projection of a strictly positive vector is strictly positive everywhere. -/
theorem bregmanProject_pos {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) (x : BitString n) :
    0 < bregmanProject δ' w x := by
  rw [bregmanProject_eq hδ0 hδ1 hw]
  exact lt_min (by positivity) (mul_pos (bregmanScale_pos hδ0 hδ1 hw) (hw x))

/-- The Bregman projection onto `IsSmoothDist δ'` belongs to `IsSmoothDist δ'`. -/
theorem bregmanProject_isSmoothDist {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) :
    IsSmoothDist δ' (bregmanProject δ' w) := by
  refine ⟨fun x => ⟨(bregmanProject_pos hδ0 hδ1 hw x).le, ?_⟩, ?_⟩
  · rw [bregmanProject_eq hδ0 hδ1 hw]
    exact min_le_left _ _
  · simp_rw [bregmanProject_eq hδ0 hδ1 hw]
    exact bregmanScale_sum hδ0 hδ1 hw

/-- The Bregman projection is a capped scaling: for `0 < δ' ≤ 1` and strictly positive `w` there
is `c > 0` with `bregmanProject δ' w x = min (1 / (δ' 2 ^ n)) (c * w x)` for every `x`. -/
theorem bregmanProject_eq_min_mul {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, bregmanProject δ' w x = min (1 / (δ' * 2 ^ n)) (c * w x) :=
  ⟨bregmanScale hδ0 hδ1 hw, bregmanScale_pos hδ0 hδ1 hw, bregmanProject_eq hδ0 hδ1 hw⟩

/-- **Generalized Pythagorean inequality for KL-Bregman projection** ([BarakHardtKale2009],
Theorem 3.1): for every `p*` in `IsSmoothDist δ'` and positive weights `q`,
`klDiv p* (bregmanProject δ' q) ≤ klDiv p* q + log (∑ y, q y)`. -/
theorem klDiv_pythagorean {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {pStar q : BitString n → ℝ} (hpStar : IsSmoothDist δ' pStar) (hq : ∀ x, 0 < q x) :
    klDiv pStar (bregmanProject δ' q) ≤ klDiv pStar q + Real.log (∑ y, q y) := by
  let p := bregmanProject δ' q
  let c := bregmanScale hδ0 hδ1 hq
  have hc : 0 < c := bregmanScale_pos hδ0 hδ1 hq
  have hp_pos : ∀ x, 0 < p x := bregmanProject_pos hδ0 hδ1 hq
  have hp_smooth : IsSmoothDist δ' p := bregmanProject_isSmoothDist hδ0 hδ1 hq
  have hZ : 0 < ∑ y, q y := sum_pos (fun y _ => hq y) univ_nonempty
  let r : BitString n → ℝ := fun x => q x / ∑ y, q y
  have hr_pos : ∀ x, 0 < r x := fun x => div_pos (hq x) hZ
  have hr_sum : ∑ x, r x = 1 := by
    rw [← sum_div, div_self hZ.ne']
  have hpyth : 0 ≤ klDiv pStar r - klDiv pStar p - klDiv p r := by
    let θ := Real.log (c * ∑ y, q y)
    have hθ_pos : 0 < c * ∑ y, q y := mul_pos hc hZ
    have hterm (x : BitString n) :
        0 ≤ (pStar x - p x) * (Real.log (p x / r x) - θ) := by
      have hp_eq : p x = min (1 / (δ' * 2 ^ n)) (c * q x) :=
        bregmanProject_eq hδ0 hδ1 hq x
      rcases le_total (c * q x) (1 / (δ' * 2 ^ n)) with hle | hge
      · have hpx_eq : p x = c * q x := hp_eq.trans (min_eq_right hle)
        have hratio : p x / r x = c * ∑ y, q y := by
          dsimp only [r]
          rw [hpx_eq]
          field_simp [hZ.ne', (hq x).ne']
        rw [hratio, sub_self, mul_zero]
      · have hpx_eq : p x = 1 / (δ' * 2 ^ n) := hp_eq.trans (min_eq_left hge)
        have hp_le : pStar x - p x ≤ 0 := by
          linarith [(hpStar.1 x).2, hpx_eq]
        have hratio : p x / r x ≤ c * ∑ y, q y := by
          dsimp only [r]
          rw [hpx_eq, div_div_eq_mul_div, div_le_iff₀ (hq x)]
          calc 1 / (δ' * 2 ^ n) * ∑ y, q y
              ≤ (c * q x) * ∑ y, q y := mul_le_mul_of_nonneg_right hge hZ.le
            _ = (c * ∑ y, q y) * q x := by ring
        have hlog_le : Real.log (p x / r x) - θ ≤ 0 := by
          dsimp only [θ]
          linarith [Real.log_le_log (div_pos (hp_pos x) (hr_pos x)) hratio]
        exact mul_nonneg_of_nonpos_of_nonpos hp_le hlog_le
    have hsum_nonneg : 0 ≤ ∑ x, (pStar x - p x) * (Real.log (p x / r x) - θ) :=
      sum_nonneg fun x _ => hterm x
    have hid (x : BitString n) :
        (if pStar x = 0 then 0 else pStar x * Real.log (pStar x / r x)) -
          (if pStar x = 0 then 0 else pStar x * Real.log (pStar x / p x)) -
          (if p x = 0 then 0 else p x * Real.log (p x / r x)) =
          (pStar x - p x) * (Real.log (p x / r x) - θ) + θ * (pStar x - p x) := by
      have hpx0 : p x ≠ 0 := (hp_pos x).ne'
      simp only [hpx0, ite_false]
      split_ifs with hs0
      · rw [hs0]
        ring
      · have hps_pos : 0 < pStar x := lt_of_le_of_ne (hpStar.1 x).1 (Ne.symm hs0)
        have hlog_eq : Real.log (pStar x / r x) - Real.log (pStar x / p x) =
            Real.log (p x / r x) := by
          rw [Real.log_div hps_pos.ne' (hr_pos x).ne', Real.log_div hps_pos.ne' hpx0,
            Real.log_div (hp_pos x).ne' (hr_pos x).ne']
          ring
        calc pStar x * Real.log (pStar x / r x) - pStar x * Real.log (pStar x / p x) -
              p x * Real.log (p x / r x)
            = (pStar x - p x) * Real.log (p x / r x) := by rw [← mul_sub, hlog_eq]; ring
          _ = (pStar x - p x) * (Real.log (p x / r x) - θ) + θ * (pStar x - p x) := by ring
    have heq : klDiv pStar r - klDiv pStar p - klDiv p r =
        ∑ x, (pStar x - p x) * (Real.log (p x / r x) - θ) := by
      dsimp only [klDiv]
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      simp_rw [hid, sum_add_distrib, ← mul_sum, sum_sub_distrib, hpStar.2, hp_smooth.2, sub_self,
        mul_zero, add_zero]
    rw [heq]
    exact hsum_nonneg
  have hkl_pr : 0 ≤ klDiv p r :=
    klDiv_nonneg (fun x => (hp_pos x).le) hr_pos hp_smooth.2 hr_sum
  have hr_shift : klDiv pStar r = klDiv pStar q + Real.log (∑ y, q y) := by
    dsimp only [klDiv, r]
    have hterm (x : BitString n) :
        (if pStar x = 0 then 0 else pStar x * Real.log (pStar x / (q x / ∑ y, q y))) =
          (if pStar x = 0 then 0 else pStar x * Real.log (pStar x / q x)) +
            pStar x * Real.log (∑ y, q y) := by
      split_ifs with hx
      · simp [hx]
      · have hps : 0 < pStar x := lt_of_le_of_ne (hpStar.1 x).1 (Ne.symm hx)
        rw [div_div_eq_mul_div, Real.log_div (mul_pos hps hZ).ne' (hq x).ne',
          Real.log_mul hps.ne' hZ.ne', Real.log_div hps.ne' (hq x).ne']
        ring
    simp_rw [hterm, sum_add_distrib, ← sum_mul, hpStar.2, one_mul]
  linarith

/-! ### Barak–Hardt–Kale smooth multiplicative-weights boosting loop -/

/-- Round-`t` smooth distribution generated by Barak–Hardt–Kale multiplicative updates with step
size `η` and exact KL-Bregman projections onto `IsSmoothDist δ'`. -/
@[expose] noncomputable def bregmanBoostDist (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) (δ' η : ℝ) : ℕ → BitString n → ℝ
  | 0 => fun _ => 1 / (2 ^ n : ℝ)
  | t + 1 =>
      let p := bregmanBoostDist f next δ' η t
      let M := fun x => δ' * 2 ^ n * p x
      let h := next M
      bregmanProject δ' fun x => p x * Real.exp (-(η * if h x = f x then (1 : ℝ) else 0))

/-- Round-`t` `δ'`-dense `[0, 1]`-valued measure `M_t x = δ' 2 ^ n · p_t x`. -/
@[expose] noncomputable def bregmanBoostMeasure (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) (δ' η : ℝ) (t : ℕ) : BitString n → ℝ :=
  fun x => δ' * 2 ^ n * bregmanBoostDist f next δ' η t x

/-- Predictor returned by the oracle/adversary on round `t` of smooth boosting. -/
@[expose] noncomputable def bregmanBoostPredictor (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) (δ' η : ℝ) (t : ℕ) : BooleanFunction n :=
  next (bregmanBoostMeasure f next δ' η t)

theorem bregmanBoostDist_pos (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (η : ℝ) : ∀ t x, 0 < bregmanBoostDist f next δ' η t x
  | 0, _ => by simp only [bregmanBoostDist]; positivity
  | t + 1, x => by
    refine bregmanProject_pos hδ0 hδ1 ?_ x
    intro y
    exact mul_pos (bregmanBoostDist_pos f next hδ0 hδ1 η t y) (Real.exp_pos _)

theorem bregmanBoostDist_isSmoothDist (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (η : ℝ) : ∀ t, IsSmoothDist δ' (bregmanBoostDist f next δ' η t)
  | 0 => isSmoothDist_uniform hδ0 hδ1
  | t + 1 => by
    refine bregmanProject_isSmoothDist hδ0 hδ1 fun y => ?_
    exact mul_pos (bregmanBoostDist_pos f next hδ0 hδ1 η t y) (Real.exp_pos _)

theorem bregmanBoostMeasure_mem_Icc (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (η : ℝ) (t : ℕ) (x : BitString n) :
    bregmanBoostMeasure f next δ' η t x ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := (bregmanBoostDist_isSmoothDist f next hδ0 hδ1 η t).1 x
  have hN : (0 : ℝ) < δ' * 2 ^ n := by positivity
  refine ⟨mul_nonneg hN.le hp.1, ?_⟩
  calc δ' * 2 ^ n * bregmanBoostDist f next δ' η t x
      ≤ δ' * 2 ^ n * (1 / (δ' * 2 ^ n)) := mul_le_mul_of_nonneg_left hp.2 hN.le
    _ = 1 := mul_one_div_cancel hN.ne'

theorem sum_bregmanBoostMeasure (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (η : ℝ) (t : ℕ) :
    ∑ x, bregmanBoostMeasure f next δ' η t x = δ' * 2 ^ n := by
  dsimp only [bregmanBoostMeasure]
  rw [← mul_sum, (bregmanBoostDist_isSmoothDist f next hδ0 hδ1 η t).2, mul_one]

/-- **Single-round KL progress** for `bregmanBoostDist`: for any comparator `p*` in
`IsSmoothDist δ'` and any `η ≥ 0`,
`klDiv p* p_{t+1} - klDiv p* p_t ≤ η * ⟨p*, a_t⟩ - η * ⟨p_t, a_t⟩ + η ^ 2 / 2`. -/
private theorem bregmanBoost_kl_step (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' η : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (hη : 0 ≤ η) {pStar : BitString n → ℝ} (hpStar : IsSmoothDist δ' pStar) (t : ℕ) :
    let p := bregmanBoostDist f next δ' η t
    let pNext := bregmanBoostDist f next δ' η (t + 1)
    let h := bregmanBoostPredictor f next δ' η t
    klDiv pStar pNext - klDiv pStar p ≤
      η * (∑ x with h x = f x, pStar x) - η * (∑ x with h x = f x, p x) + η ^ 2 / 2 := by
  intro p pNext h
  let a : BitString n → ℝ := fun x => if h x = f x then 1 else 0
  let q : BitString n → ℝ := fun x => p x * Real.exp (-(η * a x))
  have hp_pos : ∀ x, 0 < p x := bregmanBoostDist_pos f next hδ0 hδ1 η t
  have hp_smooth : IsSmoothDist δ' p := bregmanBoostDist_isSmoothDist f next hδ0 hδ1 η t
  have hq_pos : ∀ x, 0 < q x := fun x => mul_pos (hp_pos x) (Real.exp_pos _)
  have hZ_pos : 0 < ∑ x, q x := sum_pos (fun x _ => hq_pos x) univ_nonempty
  have hpyth : klDiv pStar pNext ≤ klDiv pStar q + Real.log (∑ x, q x) :=
    klDiv_pythagorean hδ0 hδ1 hpStar hq_pos
  have hq_diff : klDiv pStar q - klDiv pStar p = η * (∑ x with h x = f x, pStar x) := by
    dsimp only [klDiv]
    rw [← sum_sub_distrib]
    have hterm (x : BitString n) :
        (if pStar x = 0 then 0 else pStar x * Real.log (pStar x / q x)) -
          (if pStar x = 0 then 0 else pStar x * Real.log (pStar x / p x)) =
          η * (if h x = f x then pStar x else 0) := by
      by_cases hs0 : pStar x = 0
      · simp [hs0]
      · have hps : 0 < pStar x := lt_of_le_of_ne (hpStar.1 x).1 (Ne.symm hs0)
        by_cases hhf : h x = f x
        · have hqeq : q x = p x * Real.exp (-η) := by simp [q, a, hhf]
          simp only [hs0, ite_false, hhf, ite_true]
          rw [hqeq, ← mul_sub, Real.log_div hps.ne' (mul_pos (hp_pos x) (Real.exp_pos _)).ne',
            Real.log_div hps.ne' (hp_pos x).ne', Real.log_mul (hp_pos x).ne' (Real.exp_pos _).ne',
            Real.log_exp]
          ring
        · have hqeq : q x = p x := by simp [q, a, hhf]
          simp [hs0, hhf, hqeq]
    simp_rw [hterm, ← mul_sum, sum_filter]
  have hZ_bound : ∑ x, q x ≤ 1 - η * (∑ x with h x = f x, p x) + η ^ 2 / 2 := by
    have hterm (x : BitString n) :
        q x ≤ p x * (1 - η * a x + η ^ 2 / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (hp_pos x).le
      have ha_nonneg : 0 ≤ a x := by dsimp only [a]; split_ifs <;> norm_num
      have hexp := Real.exp_neg_le_one_sub_add_sq_div_two (mul_nonneg hη ha_nonneg)
      have ha_sq : (η * a x) ^ 2 ≤ η ^ 2 := by
        dsimp only [a]
        split_ifs <;> nlinarith [sq_nonneg η]
      linarith
    calc ∑ x, q x ≤ ∑ x, p x * (1 - η * a x + η ^ 2 / 2) := sum_le_sum fun x _ => hterm x
      _ = (1 + η ^ 2 / 2) * ∑ x, p x - η * ∑ x, p x * a x := by
          have hexp : ∀ x, p x * (1 - η * a x + η ^ 2 / 2) =
              (1 + η ^ 2 / 2) * p x - η * (p x * a x) := fun _ => by ring
          simp_rw [hexp, sum_sub_distrib, ← mul_sum]
      _ = 1 - η * (∑ x with h x = f x, p x) + η ^ 2 / 2 := by
          rw [hp_smooth.2, mul_one]
          have hfilter : ∑ x, p x * a x = ∑ x with h x = f x, p x := by
            rw [sum_filter]
            refine sum_congr rfl fun x _ => by
              change p x * (if h x = f x then 1 else 0) = if h x = f x then p x else 0
              split_ifs <;> ring
          rw [hfilter]
          ring
  have hlogZ : Real.log (∑ x, q x) ≤ -η * (∑ x with h x = f x, p x) + η ^ 2 / 2 := by
    linarith [Real.log_le_sub_one_of_pos hZ_pos, hZ_bound]
  linarith

/-- **Barak–Hardt–Kale KL regret bound** ([BarakHardtKale2009]): over `T` smooth boosting rounds
with learning rate `η > 0` and density cap `0 < δ' ≤ 1`, every `p*` in `IsSmoothDist δ'`
satisfies `∑ t < T, ⟨p_t, a_t⟩ ≤ ∑ t < T, ⟨p*, a_t⟩ + (η / 2) * T + log (1 / δ') / η`. -/
theorem bregmanBoost_kl_regret (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' η : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (hη : 0 < η) (T : ℕ) {pStar : BitString n → ℝ} (hpStar : IsSmoothDist δ' pStar) :
    ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' η t x = f x,
        bregmanBoostDist f next δ' η t x ≤
      ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' η t x = f x, pStar x +
        (η / 2) * T + Real.log (1 / δ') / η := by
  have hstep (t : ℕ) (_ : t ∈ range T) :
      klDiv pStar (bregmanBoostDist f next δ' η (t + 1)) -
          klDiv pStar (bregmanBoostDist f next δ' η t) ≤
        η * (∑ x with bregmanBoostPredictor f next δ' η t x = f x, pStar x) -
          η * (∑ x with bregmanBoostPredictor f next δ' η t x = f x,
            bregmanBoostDist f next δ' η t x) + η ^ 2 / 2 :=
    bregmanBoost_kl_step f next hδ0 hδ1 hη.le hpStar t
  have htel : klDiv pStar (bregmanBoostDist f next δ' η T) -
      klDiv pStar (bregmanBoostDist f next δ' η 0) ≤
      ∑ t ∈ range T, (η * (∑ x with bregmanBoostPredictor f next δ' η t x = f x, pStar x) -
        η * (∑ x with bregmanBoostPredictor f next δ' η t x = f x,
          bregmanBoostDist f next δ' η t x) + η ^ 2 / 2) := by
    calc klDiv pStar (bregmanBoostDist f next δ' η T) -
          klDiv pStar (bregmanBoostDist f next δ' η 0)
        = ∑ t ∈ range T, (klDiv pStar (bregmanBoostDist f next δ' η (t + 1)) -
            klDiv pStar (bregmanBoostDist f next δ' η t)) :=
          (sum_range_sub (fun t => klDiv pStar (bregmanBoostDist f next δ' η t)) T).symm
      _ ≤ _ := sum_le_sum hstep
  have hkl_T_nonneg : 0 ≤ klDiv pStar (bregmanBoostDist f next δ' η T) :=
    klDiv_nonneg (fun x => (hpStar.1 x).1) (bregmanBoostDist_pos f next hδ0 hδ1 η T) hpStar.2
      (bregmanBoostDist_isSmoothDist f next hδ0 hδ1 η T).2
  have hkl_0_le : klDiv pStar (bregmanBoostDist f next δ' η 0) ≤ Real.log (1 / δ') :=
    klDiv_uniform_le hδ0 hpStar
  have hsum_eq :
      ∑ t ∈ range T, (η * (∑ x with bregmanBoostPredictor f next δ' η t x = f x, pStar x) -
          η * (∑ x with bregmanBoostPredictor f next δ' η t x = f x,
            bregmanBoostDist f next δ' η t x) + η ^ 2 / 2) =
        η * (∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' η t x = f x, pStar x) -
          η * (∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' η t x = f x,
            bregmanBoostDist f next δ' η t x) + (η ^ 2 / 2) * T := by
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    ring
  have hmul : η * (∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' η t x = f x,
      bregmanBoostDist f next δ' η t x) ≤
      η * (∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' η t x = f x, pStar x +
        (η / 2) * T + Real.log (1 / δ') / η) := by
    rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne']
    nlinarith [htel, hkl_T_nonneg, hkl_0_le, hsum_eq, show η * ((η / 2) * T) = (η ^ 2 / 2) * T
      by ring]
  exact le_of_mul_le_mul_left hmul hη

/-- Core conversion from a strict smooth-boosting round-sum inequality on `bregmanBoostDist` to
strictly above-`1 / 2` average agreement on every `δ'`-dense measure `M`. -/
private theorem bregmanBoost_avg_agree_gt_of_round_sum (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' ε : ℝ} {T : ℕ} (hδ0 : 0 < δ')
    (hδ1 : δ' ≤ 1) (hε : 0 < ε)
    (hsum_gt : (1 / 2 : ℝ) * T + (ε / 2) * T + Real.log (1 / δ') / ε <
      ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' ε t x = f x,
        bregmanBoostDist f next δ' ε t x)
    {M : BitString n → ℝ} (hM01 : ∀ x, M x ∈ Set.Icc (0 : ℝ) 1)
    (hMmass : δ' * 2 ^ n ≤ ∑ x, M x) :
    (1 / 2 : ℝ) * T * ∑ x, M x <
      ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, M x := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hS : 0 < ∑ x, M x := lt_of_lt_of_le (mul_pos hδ0 hN) hMmass
  let pStar : BitString n → ℝ := fun x => M x / ∑ y, M y
  have hpStar : IsSmoothDist δ' pStar := isSmoothDist_div_sum hδ0 hM01 hMmass
  have hreg := bregmanBoost_kl_regret f next hδ0 hδ1 hε T hpStar
  have hpStar_gt : (1 / 2 : ℝ) * T <
      ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, pStar x := by
    linarith
  have hmul := mul_lt_mul_of_pos_right hpStar_gt hS
  have hrewrite :
      (∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, pStar x) *
          ∑ y, M y =
        ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, M x := by
    rw [sum_mul]
    refine sum_congr rfl fun t _ => ?_
    dsimp only [pStar]
    rw [← sum_div, div_mul_cancel₀ _ hS.ne']
  linarith [hmul, hrewrite]

/-- Rescales a per-round `bregmanBoostMeasure` agreement lower bound to `bregmanBoostDist`. -/
private theorem bregmanBoost_dist_agree_of_measure (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) (δ' ε : ℝ) (t : ℕ) :
    ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, bregmanBoostMeasure f next δ' ε t x =
      (δ' * 2 ^ n) *
        ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, bregmanBoostDist f next δ' ε t x := by
  simp only [bregmanBoostMeasure, ← mul_sum]

/-- If each boosted round achieves non-strict agreement `(1 / 2 + ε) * ∑ M_t ≤ ∑_{h_t = f} M_t`
and `2 * log (1 / δ') < ε ^ 2 * T`, then the average agreement on every `δ'`-dense measure strictly
exceeds `1 / 2`. -/
private theorem bregmanBoost_avg_agree_gt_of_le (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' ε : ℝ} {T : ℕ} (hδ0 : 0 < δ')
    (hδ1 : δ' ≤ 1) (hε : 0 < ε) (hT : 2 * Real.log (1 / δ') < ε ^ 2 * T)
    (hround : ∀ t < T, (1 / 2 + ε) * ∑ x, bregmanBoostMeasure f next δ' ε t x ≤
      ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, bregmanBoostMeasure f next δ' ε t x)
    {M : BitString n → ℝ} (hM01 : ∀ x, M x ∈ Set.Icc (0 : ℝ) 1)
    (hMmass : δ' * 2 ^ n ≤ ∑ x, M x) :
    (1 / 2 : ℝ) * T * ∑ x, M x <
      ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, M x := by
  have hden : (0 : ℝ) < δ' * 2 ^ n := by positivity
  have hsum_round : (1 / 2 + ε) * T ≤
      ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' ε t x = f x,
        bregmanBoostDist f next δ' ε t x := by
    calc (1 / 2 + ε) * T = ∑ _t ∈ range T, (1 / 2 + ε) := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun t ht => by
          have hr := hround t (mem_range.mp ht)
          rw [sum_bregmanBoostMeasure f next hδ0 hδ1,
            bregmanBoost_dist_agree_of_measure f next δ' ε, mul_comm (1 / 2 + ε)] at hr
          exact le_of_mul_le_mul_left hr hden
  have hlog : Real.log (1 / δ') / ε < (ε / 2) * T := (div_lt_iff₀ hε).mpr (by nlinarith)
  exact bregmanBoost_avg_agree_gt_of_round_sum f next hδ0 hδ1 hε (by linarith) hM01 hMmass

/-- Variant of `bregmanBoost_avg_agree_gt_of_le` under strict round advantage `<` and the
non-strict round condition `2 * log (1 / δ') ≤ ε ^ 2 * T`. -/
private theorem bregmanBoost_avg_agree_gt_of_lt (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' ε : ℝ} {T : ℕ} (hδ0 : 0 < δ')
    (hδ1 : δ' ≤ 1) (hε : 0 < ε) (hT0 : 1 ≤ T) (hT : 2 * Real.log (1 / δ') ≤ ε ^ 2 * T)
    (hround : ∀ t < T, (1 / 2 + ε) * ∑ x, bregmanBoostMeasure f next δ' ε t x <
      ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, bregmanBoostMeasure f next δ' ε t x)
    {M : BitString n → ℝ} (hM01 : ∀ x, M x ∈ Set.Icc (0 : ℝ) 1)
    (hMmass : δ' * 2 ^ n ≤ ∑ x, M x) :
    (1 / 2 : ℝ) * T * ∑ x, M x <
      ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, M x := by
  have hden : (0 : ℝ) < δ' * 2 ^ n := by positivity
  have hsum_round : (1 / 2 + ε) * T <
      ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' ε t x = f x,
        bregmanBoostDist f next δ' ε t x := by
    calc (1 / 2 + ε) * T = ∑ _t ∈ range T, (1 / 2 + ε) := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
      _ < _ := sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun t ht => by
          have hr := hround t (mem_range.mp ht)
          rw [sum_bregmanBoostMeasure f next hδ0 hδ1,
            bregmanBoost_dist_agree_of_measure f next δ' ε, mul_comm (1 / 2 + ε)] at hr
          exact lt_of_mul_lt_mul_left hr hden.le
  have hlog : Real.log (1 / δ') / ε ≤ (ε / 2) * T := (div_le_iff₀ hε).mpr (by nlinarith)
  exact bregmanBoost_avg_agree_gt_of_round_sum f next hδ0 hδ1 hε (by linarith) hM01 hMmass

/-! ### Paired-threshold conversion from `2δ`-dense boosting to `< δ` error -/

/-- Disagreement count characterization for complementary thresholds `j` and `T + 1 - j` when
`j ≤ T`. -/
private lemma threshold_pair_disagree_iff (f : BooleanFunction n) {T : ℕ}
    (h : Fin T → BooleanFunction n) {j : ℕ} (hj : j ≤ T) (x : BitString n) :
    let α : ℕ := #{l : Fin T | h l x = f x}
    (threshold T j (fun l => h l x) ≠ f x ↔ (if f x = true then α < j else α ≤ T - j)) ∧
      (threshold T (T + 1 - j) (fun l => h l x) ≠ f x ↔
        (if f x = true then α ≤ T - j else α < j)) := by
  intro α
  let c : ℕ := BitString.weight (fun l : Fin T => h l x)
  have hαc : if f x = true then α = c else α = T - c := by
    cases hfx : f x
    · have hsplit := card_filter_add_card_filter_not (s := univ) (fun l : Fin T => h l x = true)
      simp only [card_univ, Fintype.card_fin] at hsplit
      have hα_eq : α = #{l : Fin T | ¬h l x = true} := by
        dsimp only [α]
        congr 1; ext l; simp [hfx]
      have hc_eq : c = #{l : Fin T | h l x = true} := by
        simp [c, BitString.weight]
      simp only [Bool.false_eq_true, ↓reduceIte, hα_eq, hc_eq]
      omega
    · have hc_eq : c = #{l : Fin T | h l x = true} := by
        simp [c, BitString.weight]
      simp only [↓reduceIte, α, hfx, hc_eq]
  have hcT : c ≤ T := by
    simpa [c, Fintype.card_fin] using BitString.weight_le (fun l : Fin T => h l x)
  constructor
  · cases hfx : f x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : (threshold T j (fun l => h l x) ≠ false) ↔
          j ≤ BitString.weight (fun l : Fin T => h l x) := by
        rw [ne_eq, Bool.not_eq_false, threshold_eq_true_iff]
      rw [hne]
      change j ≤ c ↔ α ≤ T - j
      simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hαc
      omega
    · simp only [↓reduceIte]
      have hne : (threshold T j (fun l => h l x) ≠ true) ↔
          BitString.weight (fun l : Fin T => h l x) < j := by
        rw [ne_eq, threshold_eq_true_iff, not_le]
      rw [hne]
      change c < j ↔ α < j
      simp only [hfx, ↓reduceIte] at hαc
      omega
  · cases hfx : f x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : (threshold T (T + 1 - j) (fun l => h l x) ≠ false) ↔
          T + 1 - j ≤ BitString.weight (fun l : Fin T => h l x) := by
        rw [ne_eq, Bool.not_eq_false, threshold_eq_true_iff]
      rw [hne]
      change T + 1 - j ≤ c ↔ α < j
      simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hαc
      omega
    · simp only [↓reduceIte]
      have hne : (threshold T (T + 1 - j) (fun l => h l x) ≠ true) ↔
          BitString.weight (fun l : Fin T => h l x) < T + 1 - j := by
        rw [ne_eq, threshold_eq_true_iff, not_le]
      rw [hne]
      change c < T + 1 - j ↔ α ≤ T - j
      simp only [hfx, ↓reduceIte] at hαc
      omega

/-- Disagreement characterization for `strictMajority T` when `T` is odd (`T = 2 * q + 1`). -/
private lemma strictMajority_odd_disagree_iff (f : BooleanFunction n) {T q : ℕ}
    (hT : T = 2 * q + 1) (h : Fin T → BooleanFunction n) (x : BitString n) :
    threshold T (q + 1) (fun l => h l x) ≠ f x ↔ #{l : Fin T | h l x = f x} ≤ q := by
  have hp := (threshold_pair_disagree_iff f h (j := q + 1) (by omega) x).1
  rw [hp]
  cases hfx : f x <;> simp [show T - (q + 1) = q by omega]

/-- Helper for sorted-tuple pairing: given `m` weights `1, …, 1, r` (`r ∈ [0, 1]`) and a sequence
`a : ℕ → ℝ` bounded pairwise by `a i + a (m - 1 - i) ≤ T` and midpoint `a 0 ≤ T / 2`, we have
`2 * ∑ i < m, w i * a i ≤ T * ∑ i < m, w i`. -/
private theorem pairing_weighted_sum_le {m : ℕ} (hm_pos : 1 ≤ m) {r T : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (a : ℕ → ℝ) (ha0 : a 0 ≤ T / 2)
    (hpair : ∀ i < m, a i + a (m - 1 - i) ≤ T) :
    let w : ℕ → ℝ := fun i => if i + 1 < m then 1 else if i + 1 = m then r else 0
    2 * ∑ i ∈ range m, w i * a i ≤ T * ∑ i ∈ range m, w i := by
  intro w
  have hrev_a : ∑ i ∈ range m, w (m - 1 - i) * a (m - 1 - i) = ∑ i ∈ range m, w i * a i := by
    simpa only [Nat.add_comm] using Finset.sum_range_reflect (fun i => w i * a i) m
  have hrev_w : ∑ i ∈ range m, w (m - 1 - i) = ∑ i ∈ range m, w i := by
    simpa only [Nat.add_comm] using Finset.sum_range_reflect w m
  have hsum_pair : 2 * ∑ i ∈ range m, w i * a i =
      ∑ i ∈ range m, (w i * a i + w (m - 1 - i) * a (m - 1 - i)) := by
    rw [sum_add_distrib, hrev_a, two_mul]
  have hsum_w : 2 * ∑ i ∈ range m, w i = ∑ i ∈ range m, (w i + w (m - 1 - i)) := by
    rw [sum_add_distrib, hrev_w, two_mul]
  have h2a0 : 2 * a 0 ≤ T := by linarith
  have hend : 2 * (a 0 + r * a (m - 1)) ≤ T * (1 + r) := by
    have hpi0 : a 0 + a (m - 1) ≤ T := by simpa only [Nat.sub_zero] using hpair 0 (by omega)
    nlinarith [mul_le_mul_of_nonneg_left h2a0 (show 0 ≤ 1 - r by linarith),
      mul_le_mul_of_nonneg_left hpi0 hr0]
  have hterm_le : ∀ i ∈ range m,
      2 * (w i * a i + w (m - 1 - i) * a (m - 1 - i)) ≤ T * (w i + w (m - 1 - i)) := by
    intro i hi
    rw [mem_range] at hi
    have hpi := hpair i hi
    have hw_lt : ∀ k, k + 1 < m → w k = 1 := fun k hk => by simp [w, hk]
    have hw_eq : ∀ k, k + 1 = m → w k = r := fun k hk => by simp [w, hk]
    by_cases hm_eq : m = 1
    · subst hm_eq
      obtain rfl : i = 0 := by omega
      rw [Nat.sub_self, hw_eq 0 rfl]
      nlinarith [mul_le_mul_of_nonneg_left h2a0 hr0]
    · by_cases hi0 : i = 0
      · subst hi0
        rw [Nat.sub_zero, hw_lt 0 (by omega), hw_eq (m - 1) (by omega), one_mul]
        exact hend
      · by_cases him : i = m - 1
        · subst him
          rw [Nat.sub_self, hw_lt 0 (by omega), hw_eq (m - 1) (by omega), one_mul]
          linarith [hend]
        · rw [hw_lt i (by omega), hw_lt (m - 1 - i) (by omega)]
          linarith
  have h4 : 4 * ∑ i ∈ range m, w i * a i ≤ 2 * T * ∑ i ∈ range m, w i := by
    calc 4 * ∑ i ∈ range m, w i * a i
        = 2 * (2 * ∑ i ∈ range m, w i * a i) := by ring
      _ = ∑ i ∈ range m, 2 * (w i * a i + w (m - 1 - i) * a (m - 1 - i)) := by
          rw [hsum_pair, mul_sum]
      _ ≤ ∑ i ∈ range m, T * (w i + w (m - 1 - i)) := sum_le_sum hterm_le
      _ = T * (2 * ∑ i ∈ range m, w i) := by rw [hsum_w, mul_sum]
      _ = 2 * T * ∑ i ∈ range m, w i := by ring
  linarith

/-- Sorted-index count bound: if `xs : Fin N ≃ BitString n` makes `i ↦ α (xs i)` monotone and
every element of `{x | pred x = true}` has `α x < α (xs i)`, then `#{x | pred x = true} ≤ i.val`. -/
private theorem card_filter_le_idx_of_monotone {N : ℕ} {α : BitString n → ℕ}
    {xs : Fin N ≃ BitString n} (hmono : Monotone fun i => α (xs i))
    (pred : BitString n → Bool) (i : Fin N)
    (hcut : ∀ x, pred x = true → α x < α (xs i)) :
    #{x | pred x = true} ≤ i.val := by
  have hsub : (univ.filter fun x => pred x = true) ⊆
      Finset.image (fun j : Fin N => xs j) (univ.filter fun j : Fin N => j.val < i.val) := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_image]
    refine ⟨xs.symm x, mem_filter.mpr ⟨mem_univ _, ?_⟩, xs.apply_symm_apply x⟩
    by_contra! hij
    have hm := hmono hij
    dsimp only at hm
    rw [xs.apply_symm_apply] at hm
    have hlt := hcut x hx.2
    omega
  calc #{x | pred x = true}
      ≤ #(Finset.image (fun j : Fin N => xs j) (univ.filter fun j : Fin N => j.val < i.val)) :=
        card_le_card hsub
    _ ≤ #{j : Fin N | j.val < i.val} := card_image_le
    _ = i.val := by
        have heq : (univ.filter fun j : Fin N => j.val < i.val) =
            (Finset.range i.val).attachFin (fun _ hk =>
              lt_trans (mem_range.mp hk) i.isLt) := by
          ext j
          simp [mem_range]
        rw [heq, card_attachFin, card_range]

/-- Complementary-threshold pairing along the sorted agreement order: if every threshold
`j ≤ T + 1` disagrees with `f` on at least `δ * 2 ^ n` inputs, then in the sorted order `xs` of
agreement counts `α x = #{l | h l x = f x}`, the first `m = ⌈2 δ 2 ^ n⌉` entries satisfy both
`α (xs i) ≤ T / 2` (for `2 * i < m`) and `α (xs i) + α (xs j) ≤ T` (for `i + j = m - 1`). -/
private theorem sorted_agreement_pair_bound (f : BooleanFunction n) {T : ℕ}
    (h : Fin T → BooleanFunction n) {δ : ℝ} {xs : Fin (2 ^ n) ≃ BitString n}
    (hmono : Monotone fun i => #{l : Fin T | h l (xs i) = f (xs i)})
    (hall : ∀ j ≤ T + 1, δ * 2 ^ n ≤ (#{x | threshold T j (fun l => h l x) ≠ f x} : ℝ)) :
    let α : BitString n → ℕ := fun x => #{l : Fin T | h l x = f x}
    let m : ℕ := Nat.ceil (2 * δ * (2 ^ n : ℕ))
    (∀ i : Fin (2 ^ n), 2 * i.val < m → α (xs i) ≤ T / 2) ∧
    (∀ i : Fin (2 ^ n), i.val < m → ∀ j : Fin (2 ^ n), j.val = m - 1 - i.val →
      α (xs i) + α (xs j) ≤ T) := by
  intro α m
  have hpair_sum (j : ℕ) (hj : j ≤ T) : m ≤ #{x | α x < j} + #{x | α x ≤ T - j} := by
    have h1 := hall j (by omega)
    have h2 := hall (T + 1 - j) (by omega)
    have hcard_eq :
        #{x | threshold T j (fun l => h l x) ≠ f x} +
            #{x | threshold T (T + 1 - j) (fun l => h l x) ≠ f x} =
          #{x | α x < j} + #{x | α x ≤ T - j} := by
      simp only [card_filter, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have hp := threshold_pair_disagree_iff f h hj x
      dsimp only at hp
      by_cases hfx : f x = true
      · rw [ite_eq_left hfx, ite_eq_left hfx] at hp
        simp only [hp.1, hp.2, α]
      · rw [ite_eq_right hfx, ite_eq_right hfx] at hp
        simp only [hp.1, hp.2, α, Nat.add_comm]
    have hceil : m ≤ #{x | threshold T j (fun l => h l x) ≠ f x} +
        #{x | threshold T (T + 1 - j) (fun l => h l x) ≠ f x} :=
      Nat.ceil_le.mpr (by cast_linarith [h1, h2])
    omega
  have hmid_count : (m + 1) / 2 ≤ #{x | α x ≤ T / 2} := by
    rcases Nat.even_or_odd T with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hp := hpair_sum q (by omega)
      have hsub : #{x | α x < q} ≤ #{x | α x ≤ q} :=
        card_le_card fun x hx => by
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          omega
      rw [show T - q = q by omega] at hp
      rw [show T / 2 = q by omega]
      omega
    · have hsm_eq : #{x | threshold T (q + 1) (fun l => h l x) ≠ f x} = #{x | α x ≤ q} :=
        congrArg card (filter_congr fun x _ => strictMajority_odd_disagree_iff f hq h x)
      have hceil_half : Nat.ceil (δ * (2 ^ n : ℕ)) ≤ #{x | α x ≤ q} :=
        Nat.ceil_le.mpr (by rw [← hsm_eq]; simpa using hall (q + 1) (by omega))
      have hceil_le : m ≤ 2 * Nat.ceil (δ * (2 ^ n : ℕ)) :=
        Nat.ceil_le.mpr (by cast_linarith [Nat.le_ceil (δ * (2 ^ n : ℕ))])
      rw [show T / 2 = q by omega]
      omega
  have hmid_idx : ∀ i : Fin (2 ^ n), 2 * i.val < m → α (xs i) ≤ T / 2 := by
    intro i hi
    by_contra hgt
    have hle_i := card_filter_le_idx_of_monotone (α := α) hmono (fun x => decide (α x ≤ T / 2)) i
      fun x hx => by rw [decide_eq_true_eq] at hx; omega
    simp only [decide_eq_true_eq] at hle_i
    omega
  refine ⟨hmid_idx, ?_⟩
  suffices hhalf : ∀ (i j : Fin (2 ^ n)), i.val < m → j.val = m - 1 - i.val → 2 * i.val < m →
      α (xs i) + α (xs j) ≤ T by
    intro i hi j hj
    rcases lt_or_ge (2 * i.val) m with h2i | h2i
    · exact hhalf i j hi hj h2i
    · rw [add_comm]
      exact hhalf j i (by omega) (by omega) (by omega)
  intro i j hi hj h2i
  have hα_mid : α (xs i) ≤ T / 2 := hmid_idx i h2i
  have hps := hpair_sum (α (xs i)) (le_trans hα_mid (Nat.div_le_self T 2))
  have hlt_le_i := card_filter_le_idx_of_monotone (α := α) hmono
    (fun x => decide (α x < α (xs i))) i fun x hx => by rwa [decide_eq_true_eq] at hx
  simp only [decide_eq_true_eq] at hlt_le_i
  by_contra! hbad
  have hle_j := card_filter_le_idx_of_monotone (α := α) hmono
    (fun x => decide (α x ≤ T - α (xs i))) j fun x hx => by rw [decide_eq_true_eq] at hx; omega
  simp only [decide_eq_true_eq] at hle_j
  omega

/-- **Core Holenstein–Barak–Hardt–Kale threshold-pairing theorem**: if a collection of `T`
predictors beats `1 / 2` in average agreement on every `2 δ`-dense measure `M`, then at least one
threshold `j ≤ T + 1` of the predictors has disagreement count strictly below `δ * 2 ^ n`. -/
private theorem exists_threshold_card_ne_lt_of_forall_smooth (f : BooleanFunction n) {T : ℕ}
    (h : Fin T → BooleanFunction n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hsmooth : ∀ M : BitString n → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      2 * δ * 2 ^ n ≤ ∑ x, M x →
      (1 / 2 : ℝ) * T * ∑ x, M x < ∑ t : Fin T, ∑ x with h t x = f x, M x) :
    ∃ j ≤ T + 1, (#{x | threshold T j (fun l => h l x) ≠ f x} : ℝ) < δ * 2 ^ n := by
  by_contra! hall
  let α : BitString n → ℕ := fun x => #{l : Fin T | h l x = f x}
  let N : ℕ := 2 ^ n
  have hN_pos : 0 < N := pow_pos (by decide) n
  let e : Fin N ≃ BitString n := (BitString.equivFin n).symm
  let xs : Fin N ≃ BitString n := (Tuple.sort fun i => α (e i)).trans e
  have hmono : Monotone fun i => α (xs i) := Tuple.monotone_sort fun i => α (e i)
  let m : ℕ := Nat.ceil (2 * δ * N)
  have hm_pos : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by positivity)
  have hm_le_N : m ≤ N := Nat.ceil_le.mpr (by nlinarith [show (0 : ℝ) < N by positivity])
  obtain ⟨hmid_idx, hpair_idx⟩ := sorted_agreement_pair_bound f h hmono hall
  let r : ℝ := 2 * δ * N - (m - 1 : ℕ)
  have hr_mem : r ∈ Set.Ioc (0 : ℝ) 1 := by
    have hm_lt : (m : ℝ) - 1 < 2 * δ * N := by
      by_cases hm1 : m = 1
      · simp only [hm1, Nat.cast_one, sub_self]; positivity
      · by_contra! hle
        have : m ≤ m - 1 := Nat.ceil_le.mpr (by rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one])
        omega
    have hle_m : 2 * δ * N ≤ (m : ℝ) := Nat.le_ceil _
    dsimp only [r]
    rw [Nat.cast_sub hm_pos, Nat.cast_one]
    exact ⟨by linarith, by linarith⟩
  let w : ℕ → ℝ := fun i => if i + 1 < m then 1 else if i + 1 = m then r else 0
  have hw_Icc : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    dsimp only [w]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨hr_mem.1.le, hr_mem.2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hw_zero_tail (g : ℕ → ℝ) :
      ∑ i : Fin N, w i.val * g i.val = ∑ i ∈ range m, w i * g i := by
    rw [Fin.sum_univ_eq_sum_range (fun i => w i * g i) N, ← sum_range_add_sum_Ico _ hm_le_N]
    have hzero : ∑ i ∈ Ico m N, w i * g i = 0 := sum_eq_zero fun i hi => by
      rw [mem_Ico] at hi
      simp [w, show ¬i + 1 < m by omega, show ¬i + 1 = m by omega]
    rw [hzero, add_zero]
  have hw_range : ∑ i : Fin N, w i.val = ∑ i ∈ range m, w i := by
    simpa only [mul_one] using hw_zero_tail (fun _ => 1)
  have hw_sum : ∑ i : Fin N, w i.val = 2 * δ * N := by
    rw [hw_range, show m = (m - 1) + 1 by omega, sum_range_succ]
    have hfirst : ∑ i ∈ range (m - 1), w i = (m - 1 : ℕ) := by
      calc ∑ i ∈ range (m - 1), w i = ∑ _i ∈ range (m - 1), (1 : ℝ) :=
            sum_congr rfl fun i hi => by simp [w, show i + 1 < m by rw [mem_range] at hi; omega]
        _ = (m - 1 : ℕ) := by simp
    have hlast : w (m - 1) = r := by simp [w, show m - 1 + 1 = m by omega]
    rw [hfirst, hlast]
    dsimp only [r]
    ring
  let M : BitString n → ℝ := fun x => w (xs.symm x).val
  have hw_eq_M : ∑ i : Fin N, w i.val = ∑ x, M x := by
    rw [← Equiv.sum_comp xs]
    exact sum_congr rfl fun i _ => by simp only [M, Equiv.symm_apply_apply]
  have hgood := hsmooth M (fun x => hw_Icc _) (by rw [← hw_eq_M, hw_sum]; simp [N])
  have hswap : (∑ t : Fin T, ∑ x with h t x = f x, M x) =
      ∑ i : Fin N, w i.val * (α (xs i) : ℝ) := by
    calc (∑ t : Fin T, ∑ x with h t x = f x, M x)
        = ∑ x, ∑ t : Fin T, if h t x = f x then M x else 0 := by
          simp_rw [sum_filter]; exact sum_comm
      _ = ∑ x, M x * (α x : ℝ) := sum_congr rfl fun x _ => by
          rw [← sum_boole, mul_sum]; exact sum_congr rfl fun t _ => by split_ifs <;> ring
      _ = ∑ i : Fin N, w i.val * (α (xs i) : ℝ) := by
          rw [← Equiv.sum_comp xs]
          exact sum_congr rfl fun i _ => by simp only [M, Equiv.symm_apply_apply]
  let a : ℕ → ℝ := fun i => if hi : i < N then (α (xs ⟨i, hi⟩) : ℝ) else 0
  have ha_range : ∑ i : Fin N, w i.val * (α (xs i) : ℝ) = ∑ i ∈ range m, w i * a i := by
    rw [← hw_zero_tail a]
    exact sum_congr rfl fun i _ => by simp [a, i.isLt]
  have ha0 : a 0 ≤ (T : ℝ) / 2 := by
    have hmid0 : α (xs ⟨0, hN_pos⟩) ≤ T / 2 :=
      hmid_idx ⟨0, hN_pos⟩ (by dsimp only [m, N] at hm_pos; dsimp only; omega)
    simp only [a, hN_pos, ↓reduceDIte]
    cast_linarith [show 2 * α (xs ⟨0, hN_pos⟩) ≤ T by omega]
  have ha_pair : ∀ i < m, a i + a (m - 1 - i) ≤ T := fun i hi => by
    have hiN : i < N := lt_of_lt_of_le hi hm_le_N
    have hjN : m - 1 - i < N := by omega
    simp only [a, hiN, hjN, ↓reduceDIte]
    exact_mod_cast hpair_idx ⟨i, hiN⟩ hi ⟨m - 1 - i, hjN⟩ rfl
  have hpair_le : 2 * ∑ i ∈ range m, w i * a i ≤ (T : ℝ) * ∑ i ∈ range m, w i :=
    pairing_weighted_sum_le hm_pos hr_mem.1.le hr_mem.2 a ha0 ha_pair
  rw [← hw_eq_M] at hgood
  rw [← ha_range, ← hw_range] at hpair_le
  linarith [hgood, hswap, hpair_le]

private theorem bregmanBoost_exists_threshold_agree_of_avg (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ ε : ℝ} {T : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (havg : ∀ M : BitString n → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      2 * δ * 2 ^ n ≤ ∑ x, M x →
      (1 / 2 : ℝ) * T * ∑ x, M x <
        ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next (2 * δ) ε t x = f x, M x) :
    ∃ j ≤ T + 1, 1 - δ < (#{x | threshold T j
      (fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val x) = f x} : ℝ) / 2 ^ n := by
  have hsmooth : ∀ M : BitString n → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      2 * δ * 2 ^ n ≤ ∑ x, M x →
      (1 / 2 : ℝ) * T * ∑ x, M x <
        ∑ t : Fin T, ∑ x with bregmanBoostPredictor f next (2 * δ) ε t.val x = f x, M x :=
    fun M hM01 hMmass => by
      rw [Fin.sum_univ_eq_sum_range (fun t =>
        ∑ x with bregmanBoostPredictor f next (2 * δ) ε t x = f x, M x) T]
      exact havg M hM01 hMmass
  obtain ⟨j, hj, hj_lt⟩ := exists_threshold_card_ne_lt_of_forall_smooth f
    (fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val) hδ0 hδ1 hsmooth
  refine ⟨j, hj, ?_⟩
  have hsplit := card_filter_add_card_filter_not (s := univ) fun x =>
    threshold T j (fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val x) = f x
  simp only [card_univ, BitString.card] at hsplit
  have hsplit' : (#{x | threshold T j (fun l : Fin T =>
      bregmanBoostPredictor f next (2 * δ) ε l.val x) = f x} : ℝ) +
      (#{x | threshold T j (fun l : Fin T =>
      bregmanBoostPredictor f next (2 * δ) ε l.val x) ≠ f x} : ℝ) = 2 ^ n := by
    exact_mod_cast hsplit
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  rw [lt_div_iff₀ hN]
  linarith

/-! ### Optimal-density (`2δ` / `δ`-from-`δ/2`) hard-core measure and `O(log(1/δ) / ε²)` bounds -/

/-- Explicit round count `⌈2 log (1 / δ') / ε ^ 2⌉ + 1` for Barak–Hardt–Kale smooth boosting,
giving `T = O(log (1 / δ') / ε ^ 2)` rounds. -/
@[expose] noncomputable def bregmanRounds (δ' ε : ℝ) : ℕ :=
  Nat.ceil (2 * Real.log (1 / δ') / ε ^ 2) + 1

/-- `bregmanRounds` is always positive. -/
theorem one_le_bregmanRounds (δ' ε : ℝ) : 1 ≤ bregmanRounds δ' ε :=
  Nat.le_add_left 1 _

/-- `bregmanRounds δ' ε` satisfies the strict smooth-boosting round condition
`2 log (1 / δ') < ε ^ 2 * T`. -/
theorem two_mul_log_lt_sq_mul_bregmanRounds {δ' ε : ℝ} (hε : 0 < ε) :
    2 * Real.log (1 / δ') < ε ^ 2 * bregmanRounds δ' ε := by
  have hceil : 2 * Real.log (1 / δ') / ε ^ 2 ≤ Nat.ceil (2 * Real.log (1 / δ') / ε ^ 2) :=
    Nat.le_ceil _
  have hcast :
      (bregmanRounds δ' ε : ℝ) = (Nat.ceil (2 * Real.log (1 / δ') / ε ^ 2) : ℝ) + 1 := by
    dsimp only [bregmanRounds]
    push_cast
    rfl
  have hlt : 2 * Real.log (1 / δ') / ε ^ 2 < (bregmanRounds δ' ε : ℝ) := by
    rw [hcast]
    linarith
  rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hlt
  linarith

/-- Quantitative upper bound `bregmanRounds δ' ε ≤ 2 log (1 / δ') / ε ^ 2 + 2`. -/
theorem bregmanRounds_le {δ' ε : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1) :
    (bregmanRounds δ' ε : ℝ) ≤ 2 * Real.log (1 / δ') / ε ^ 2 + 2 := by
  have hlog0 : 0 ≤ 2 * Real.log (1 / δ') :=
    mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div hδ0).mpr hδ1))
  have hlt := Nat.ceil_lt_add_one (div_nonneg hlog0 (sq_nonneg ε))
  have hcast :
      (bregmanRounds δ' ε : ℝ) = (Nat.ceil (2 * Real.log (1 / δ') / ε ^ 2) : ℝ) + 1 := by
    dsimp only [bregmanRounds]
    push_cast
    rfl
  linarith

/-- Best-threshold index over `j ∈ {0, …, T + 1}` maximizing agreement with `f`, chosen by
`Classical.choose`; it reads all of `f`, so it is not an algorithm. -/
noncomputable def bregmanBoostBestThreshold (f : BooleanFunction n) {T : ℕ}
    (h : Fin T → BooleanFunction n) : ℕ :=
  Classical.choose <| (range (T + 2)).exists_max_image
    (fun j => #{x | threshold T j (fun l => h l x) = f x}) (nonempty_range_iff.2 (by omega))

/-- `bregmanBoostBestThreshold` lies in `{0, …, T + 1}`. -/
theorem bregmanBoostBestThreshold_le (f : BooleanFunction n) {T : ℕ}
    (h : Fin T → BooleanFunction n) :
    bregmanBoostBestThreshold f h ≤ T + 1 := by
  have hm := (Classical.choose_spec <| (range (T + 2)).exists_max_image
    (fun j => #{x | threshold T j (fun l => h l x) = f x})
    (nonempty_range_iff.2 (by omega))).1
  rw [mem_range] at hm
  exact Nat.lt_succ_iff.mp hm

/-- `bregmanBoostBestThreshold` achieves at least the agreement of every threshold `j ≤ T + 1`. -/
theorem le_card_eq_bregmanBoostBestThreshold (f : BooleanFunction n) {T : ℕ}
    (h : Fin T → BooleanFunction n) {j : ℕ} (hj : j ≤ T + 1) :
    #{x | threshold T j (fun l => h l x) = f x} ≤
      #{x | threshold T (bregmanBoostBestThreshold f h) (fun l => h l x) = f x} :=
  (Classical.choose_spec <| (range (T + 2)).exists_max_image
    (fun k => #{x | threshold T k (fun l => h l x) = f x})
    (nonempty_range_iff.2 (by omega))).2 j (mem_range.mpr (by omega))

/-- Core boosting step combining per-round strict-advantage predictors into a threshold predictor
with complexity `≤ T s + (2 + T (2 (T + 2)))` beating `1 - δ` overall. -/
private theorem bregmanBoost_threshold_of_round_spec (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {s T : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) (hT0 : 1 ≤ T) (hT : 2 * Real.log (1 / (2 * δ)) ≤ ε ^ 2 * T)
    (hround : ∀ t < T,
      complexity interpretation (single (bregmanBoostPredictor f next (2 * δ) ε t)) ≤ s ∧
        (1 / 2 + ε) * ∑ x, bregmanBoostMeasure f next (2 * δ) ε t x <
          ∑ x with bregmanBoostPredictor f next (2 * δ) ε t x = f x,
            bregmanBoostMeasure f next (2 * δ) ε t x) :
    let j := bregmanBoostBestThreshold f
      (fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val)
    let g : BooleanFunction n := fun x =>
      threshold T j fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val x
    j ≤ T + 1 ∧ complexity interpretation (single g) ≤ T * s + (2 + T * (2 * (T + 2))) ∧
      1 - δ < (#{x | g x = f x} : ℝ) / 2 ^ n := by
  have hδ'0 : 0 < 2 * δ := by positivity
  have hδ'1 : 2 * δ ≤ 1 := by linarith
  obtain ⟨j₀, hj₀, hgt₀⟩ := bregmanBoost_exists_threshold_agree_of_avg f next hδ0 hδ1
    fun _ hM01 hMmass => bregmanBoost_avg_agree_gt_of_lt f next hδ'0 hδ'1 hε hT0 hT
      (fun t ht => (hround t ht).2) hM01 hMmass
  let hvec : Fin T → BooleanFunction n :=
    fun l => bregmanBoostPredictor f next (2 * δ) ε l.val
  let j := bregmanBoostBestThreshold f hvec
  let g : BooleanFunction n := fun x => threshold T j fun l => hvec l x
  exact ⟨bregmanBoostBestThreshold_le f hvec,
    complexity_threshold_pi_le_of_le hvec fun l => (hround l.val l.isLt).1,
    lt_of_lt_of_le hgt₀ (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (le_card_eq_bregmanBoostBestThreshold f hvec hj₀)) (by positivity))⟩

/-- **Holenstein's optimal-density hard-core lemma** ([Holenstein2005], Lemma 2.1;
[BarakHardtKale2009]), measure form: let `0 < δ ≤ 1 / 2`, `0 < ε`, and `1 ≤ T` with
`2 log (1 / (2 δ)) ≤ ε ^ 2 * T`. If every De Morgan circuit of complexity at most
`T s + (2 + T (2 (T + 2)))` agrees with `f` on at most a `1 - δ` fraction of the inputs, then `f`
has a hard-core measure of **optimal density `2 δ`** against circuits of size `s` with advantage
`ε`. -/
theorem exists_isHardCoreMeasure_two_mul {f : BooleanFunction n} {s T : ℕ} {δ ε : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) (hT0 : 1 ≤ T) (hT : 2 * Real.log (1 / (2 * δ)) ≤ ε ^ 2 * T)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ T * s + (2 + T * (2 * (T + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ) :
    ∃ M, IsHardCoreMeasure f s (2 * δ) ε M := by
  by_contra hno
  have key (M : BitString n → ℝ) : ∃ g : BooleanFunction n,
      (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) → 2 * δ * 2 ^ n ≤ ∑ x, M x →
        complexity interpretation (single g) ≤ s ∧
          (1 / 2 + ε) * ∑ x, M x < ∑ x with g x = f x, M x := by
    by_cases hM : (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) ∧ 2 * δ * 2 ^ n ≤ ∑ x, M x
    · by_contra! hall
      exact hno ⟨M, hM.1, hM.2, fun g hg => (hall g).2.2 hg⟩
    · exact ⟨fun _ => false, fun h1 h2 => absurd ⟨h1, h2⟩ hM⟩
  choose next hnext using key
  obtain ⟨-, hcomp, hj_gt⟩ := bregmanBoost_threshold_of_round_spec f next hδ hδ1 hε hT0 hT
    fun t _ => hnext _ (bregmanBoostMeasure_mem_Icc f next (by positivity) (by linarith) ε t)
      (sum_bregmanBoostMeasure f next (by positivity) (by linarith) ε t).ge
  exact absurd (hf _ hcomp) (not_le_of_gt hj_gt)

/-- **Holenstein's Lemma 2.1 in `(δ / 2)`-hardness → `δ`-density form** ([Holenstein2005]):
if every circuit of complexity at most `T s + (2 + T (2 (T + 2)))` errs on at least a `δ / 2`
fraction of inputs (`0 < δ ≤ 1`, `2 log (1 / δ) ≤ ε ^ 2 * T`), then `f` has a hard-core measure of
density `δ` against size `s` with advantage `ε`. -/
theorem exists_isHardCoreMeasure_optimal {f : BooleanFunction n} {s T : ℕ} {δ ε : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hε : 0 < ε) (hT0 : 1 ≤ T) (hT : 2 * Real.log (1 / δ) ≤ ε ^ 2 * T)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ T * s + (2 + T * (2 * (T + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ / 2) :
    ∃ M, IsHardCoreMeasure f s δ ε M := by
  have h2 : 2 * (δ / 2) = δ := by ring
  rw [← h2]
  exact exists_isHardCoreMeasure_two_mul (by positivity) (by linarith) hε hT0
    (by simpa [h2] using hT) hf

/-- **Logarithmic-round hard-core measure (`T = bregmanRounds δ ε ≤ 2 log (1 / δ) / ε ^ 2 + 2`)**:
hardness at size `bregmanRounds δ ε * s + (2 + bregmanRounds δ ε * (2 * (bregmanRounds δ ε + 2)))`
with error `≥ δ / 2` gives a `δ`-dense hard-core measure against size `s` with advantage `ε`. -/
theorem exists_isHardCoreMeasure_optimal_log {f : BooleanFunction n} {s : ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤
        bregmanRounds δ ε * s + (2 + bregmanRounds δ ε * (2 * (bregmanRounds δ ε + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ / 2) :
    ∃ M, IsHardCoreMeasure f s δ ε M :=
  exists_isHardCoreMeasure_optimal hδ hδ1 hε (one_le_bregmanRounds δ ε)
    (two_mul_log_lt_sq_mul_bregmanRounds hε).le hf

/-! ### Optimal-density hard-core sets and sharper Yao XOR lemma -/

/-- **Holenstein's optimal-density hard-core lemma, set form** ([Holenstein2005], Lemma 2.1;
[BarakHardtKale2009]): from `δ`-hardness (`0 < δ < 1 / 2`) in `T` rounds with
`2 log (1 / (2 δ)) ≤ ε ^ 2 * T` and the
`CslibFrontier/Computability/Circuit/Boolean/HardCore/Set.lean` counting condition, `f` has a
hard-core set `H` of density `2 δ` (`#H ≥ 2 δ * 2 ^ n`) with advantage `ε + 2 γ`. -/
theorem exists_isHardCoreSet_two_mul {f : BooleanFunction n} {s T : ℕ} {δ ε γ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1 / 2) (hε : 0 < ε) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hT0 : 1 ≤ T)
    (hT : 2 * Real.log (1 / (2 * δ)) ≤ ε ^ 2 * T)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ T * s + (2 + T * (2 * (T + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ)
    (hcount : ((computableFunctions n s).ncard + 1) *
      Real.exp (-2 * (γ * (2 * δ) * (1 - 2 * δ)) ^ 2 * 2 ^ n) < 1) :
    ∃ H, IsHardCoreSet f s (2 * δ) (ε + 2 * γ) H := by
  obtain ⟨M, hM⟩ := exists_isHardCoreMeasure_two_mul hδ hδ1.le hε hT0 hT hf
  exact hM.exists_isHardCoreSet (by positivity) (by linarith) hε.le hγ hγ1 hcount

/-- **Holenstein's Lemma 2.1, set form (`δ`-density from `(δ / 2)`-hardness)**: for `0 < δ < 1`,
`2 log (1 / δ) ≤ ε ^ 2 * T`, and the counting condition, `(δ / 2)`-hardness against size
`T s + 2 + 2 T (T + 2)` yields a hard-core `Finset` `H` of density `δ` (`#H ≥ δ * 2 ^ n`)
against size `s` with advantage `ε + 2 γ`. -/
theorem exists_isHardCoreSet_optimal {f : BooleanFunction n} {s T : ℕ} {δ ε γ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hε : 0 < ε) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hT0 : 1 ≤ T)
    (hT : 2 * Real.log (1 / δ) ≤ ε ^ 2 * T)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ T * s + (2 + T * (2 * (T + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ / 2)
    (hcount : ((computableFunctions n s).ncard + 1) *
      Real.exp (-2 * (γ * δ * (1 - δ)) ^ 2 * 2 ^ n) < 1) :
    ∃ H, IsHardCoreSet f s δ (ε + 2 * γ) H := by
  have h2 : 2 * (δ / 2) = δ := by ring
  rw [← h2]
  exact exists_isHardCoreSet_two_mul (by positivity) (by linarith) hε hγ hγ1 hT0
    (by simpa [h2] using hT) hf (by simpa [h2] using hcount)

/-- **Sharper Yao's XOR lemma** from Holenstein–Barak–Hardt–Kale boosting: under `δ`-hardness
(`0 < δ ≤ 1 / 2`) in `T = O(log (1 / δ) / ε ^ 2)` rounds (`2 log (1 / (2 δ)) ≤ ε ^ 2 * T`),
every circuit of size `s` agrees with `xorPower f k` on at most
`1 / 2 + ε + (1 / 2 - ε) (1 - 2 δ) ^ k` fraction of inputs, doubling the decay rate from
`1 - δ` to `1 - 2 δ` and reducing boosting round loss from `1 / (ε² δ²)` to `log (1 / δ) / ε²`. -/
theorem card_eq_xorPower_div_le_two_mul {f : BooleanFunction n} {s T : ℕ} {δ ε : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hT0 : 1 ≤ T)
    (hT : 2 * Real.log (1 / (2 * δ)) ≤ ε ^ 2 * T)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ T * (s + 3) + (2 + T * (2 * (T + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ)
    (k : ℕ) {g : BooleanFunction (k * n)} (hg : complexity interpretation (single g) ≤ s) :
    (#{x | g x = xorPower f k x} : ℝ) / 2 ^ (k * n) ≤
      1 / 2 + ε + (1 / 2 - ε) * (1 - 2 * δ) ^ k :=
  let ⟨_, hM⟩ := exists_isHardCoreMeasure_two_mul hδ hδ1 hε hT0 hT hf
  hM.card_eq_xorPower_div_le hε' k hg

/-- Average-case hardness (`IsAverageCaseHard`) for `xorPower f k` under Holenstein–BHK
parameters. -/
theorem isAverageCaseHard_xorPower_two_mul {f : BooleanFunction n} {s T : ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hT0 : 1 ≤ T)
    (hT : 2 * Real.log (1 / (2 * δ)) ≤ ε ^ 2 * T)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ T * (s + 3) + (2 + T * (2 * (T + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ)
    {k : ℕ} (hk : ε + (1 / 2 - ε) * (1 - 2 * δ) ^ k ≤ 1 / s) :
    IsAverageCaseHard (xorPower f k) s := fun _ hg => by
  have h := card_eq_xorPower_div_le_two_mul hδ hδ1 hε hε' hT0 hT hf k hg
  linarith

/-! ### Non-uniform smooth oracle boosting (after [BarakHardtKale2009], Theorem 1.1) -/

/-- The strict round condition `2 log (1 / δ') < ε ^ 2 * T` with `δ' ≤ 1` forces `1 ≤ T`. -/
private theorem one_le_of_two_mul_log_lt {δ' ε : ℝ} {T : ℕ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (hT : 2 * Real.log (1 / δ') < ε ^ 2 * T) : 1 ≤ T := by
  rcases Nat.eq_zero_or_pos T with rfl | hpos
  · have hlog : 0 ≤ Real.log (1 / δ') := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    simp only [Nat.cast_zero, mul_zero] at hT
    linarith
  · omega

/-- **Smooth oracle boosting with fixed `strictMajority`** (after [BarakHardtKale2009],
Theorem 1.1, as a non-uniform round bound with exact projections): for an arbitrary map `next`
returning a predictor with agreement at least `1 / 2 + ε` on every `δ'`-dense measure
(`0 < δ' ≤ 1`), the `T` predictors of the Bregman-projected multiplicative-weight rounds with
`2 log (1 / δ') < ε ^ 2 * T` have a strict majority agreeing with `f` on strictly more than a
`1 - δ'` fraction of `BitString n`. -/
theorem bregmanBoost_strictMajority_agree_gt (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' ε : ℝ} {T : ℕ} (hδ0 : 0 < δ')
    (hδ1 : δ' ≤ 1) (hε : 0 < ε) (hT : 2 * Real.log (1 / δ') < ε ^ 2 * T)
    (horacle : ∀ M : BitString n → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      δ' * 2 ^ n ≤ ∑ x, M x → (1 / 2 + ε) * ∑ x, M x ≤ ∑ x with next M x = f x, M x) :
    1 - δ' <
      (#{x | strictMajority T (fun l : Fin T => bregmanBoostPredictor f next δ' ε l.val x) =
        f x} : ℝ) / 2 ^ n := by
  have hT0 : 1 ≤ T := one_le_of_two_mul_log_lt hδ0 hδ1 hT
  let g : BooleanFunction n :=
    fun x => strictMajority T fun l : Fin T => bregmanBoostPredictor f next δ' ε l.val x
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  rw [lt_div_iff₀ hN]
  by_contra! hle
  let B : Finset (BitString n) := univ.filter fun x => g x ≠ f x
  have hsplit := card_filter_add_card_filter_not (s := univ) fun x => g x = f x
  simp only [card_univ, BitString.card] at hsplit
  have hsplit' : (#{x | g x = f x} : ℝ) + (#B : ℝ) = 2 ^ n := by
    have hBeq : B = univ.filter fun x => ¬g x = f x := rfl
    rw [hBeq]
    exact_mod_cast hsplit
  have hBmass : δ' * 2 ^ n ≤ (#B : ℝ) := by linarith
  have hBpos : (0 : ℝ) < (#B : ℝ) := lt_of_lt_of_le (mul_pos hδ0 hN) hBmass
  let M : BitString n → ℝ := fun x => if x ∈ B then δ' * 2 ^ n / (#B : ℝ) else 0
  have hM01 : ∀ x, M x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    dsimp only [M]
    split_ifs
    · exact ⟨div_nonneg (by positivity) hBpos.le, (div_le_one hBpos).mpr hBmass⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hMsum : ∑ x, M x = δ' * 2 ^ n := by
    simp only [M, ← sum_filter, sum_const, nsmul_eq_mul]
    have hfilt : (univ.filter fun x => x ∈ B) = B := by ext x; simp
    rw [hfilt, mul_div_cancel₀ _ hBpos.ne']
  have hround : ∀ t < T, (1 / 2 + ε) * ∑ x, bregmanBoostMeasure f next δ' ε t x ≤
      ∑ x with bregmanBoostPredictor f next δ' ε t x = f x,
        bregmanBoostMeasure f next δ' ε t x := fun t _ =>
    horacle (bregmanBoostMeasure f next δ' ε t)
      (bregmanBoostMeasure_mem_Icc f next hδ0 hδ1 ε t)
      (sum_bregmanBoostMeasure f next hδ0 hδ1 ε t).ge
  have havg := bregmanBoost_avg_agree_gt_of_le f next hδ0 hδ1 hε hT hround hM01 hMsum.ge
  rw [← Fin.sum_univ_eq_sum_range (fun t =>
    ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, M x) T] at havg
  -- On every `x ∈ B`, at most `T / 2` of the predictors agree with `f x`.
  have hupper : ∑ t : Fin T, ∑ x with bregmanBoostPredictor f next δ' ε t.val x = f x, M x ≤
      (1 / 2 : ℝ) * T * ∑ x, M x := by
    have hswap : (∑ t : Fin T, ∑ x with bregmanBoostPredictor f next δ' ε t.val x = f x, M x) =
        ∑ x ∈ B, M x * (#{l : Fin T | bregmanBoostPredictor f next δ' ε l.val x = f x} : ℝ) := by
      have hM_out : ∀ x ∉ B, M x = 0 := fun x hx => by simp [M, hx]
      calc (∑ t : Fin T, ∑ x with bregmanBoostPredictor f next δ' ε t.val x = f x, M x)
          = ∑ x, ∑ t : Fin T,
              if bregmanBoostPredictor f next δ' ε t.val x = f x then M x else 0 := by
            simp_rw [sum_filter]; exact sum_comm
        _ = ∑ x ∈ B, ∑ t : Fin T,
              if bregmanBoostPredictor f next δ' ε t.val x = f x then M x else 0 := by
            rw [← sum_subset (subset_univ B)]
            intro x _ hxB
            exact sum_eq_zero fun t _ => by split_ifs <;> simp [hM_out x hxB]
        _ = ∑ x ∈ B,
            M x * (#{l : Fin T | bregmanBoostPredictor f next δ' ε l.val x = f x} : ℝ) := by
            refine sum_congr rfl fun x _ => ?_
            rw [← sum_boole, mul_sum]
            exact sum_congr rfl fun t _ => by split_ifs <;> ring
    have hB_le : ∀ x ∈ B,
        (#{l : Fin T | bregmanBoostPredictor f next δ' ε l.val x = f x} : ℝ) ≤ (T : ℝ) / 2 := by
      intro x hx
      have hgx : g x ≠ f x := (mem_filter.mp hx).2
      rw [show g x = BitString.strictMajorityOn univ (fun l : Fin T =>
          bregmanBoostPredictor f next δ' ε l.val x) from strictMajority_eq_strictMajorityOn _]
        at hgx
      have hcard := BitString.card_filter_eq_le_half_of_strictMajorityOn_ne univ _ (f x) hgx
      simp only [card_univ, Fintype.card_fin] at hcard
      cast_linarith [show 2 * #{l : Fin T | bregmanBoostPredictor f next δ' ε l.val x = f x} ≤ T
        by omega]
    calc ∑ t : Fin T, ∑ x with bregmanBoostPredictor f next δ' ε t.val x = f x, M x
        = ∑ x ∈ B, M x * (#{l : Fin T | bregmanBoostPredictor f next δ' ε l.val x = f x} : ℝ) :=
            hswap
      _ ≤ ∑ x ∈ B, M x * ((T : ℝ) / 2) :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hB_le x hx) (hM01 x).1
      _ = ((T : ℝ) / 2) * ∑ x ∈ B, M x := by rw [← sum_mul]; ring
      _ = (1 / 2 : ℝ) * T * ∑ x, M x := by
          have heq : ∑ x ∈ B, M x = ∑ x, M x :=
            sum_subset (subset_univ B) fun x _ hx => by simp [M, hx]
          rw [heq]; ring
  linarith

/-- **Optimal-density smooth oracle boosting** (after [Holenstein2005], Lemma 2.1, and
[BarakHardtKale2009], Theorem 1.1, as a non-uniform round bound): for an arbitrary map `next` with
agreement `≥ 1 / 2 + ε` on every `2 δ`-dense measure (`0 < δ ≤ 1 / 2`), `T` rounds with
`2 log (1 / (2 δ)) < ε ^ 2 * T` yield a threshold `j ≤ T + 1` beating `1 - δ` overall (one such
index is `bregmanBoostBestThreshold`). -/
theorem bregmanBoost_exists_threshold_agree_gt (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ ε : ℝ} {T : ℕ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) (hT : 2 * Real.log (1 / (2 * δ)) < ε ^ 2 * T)
    (horacle : ∀ M : BitString n → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      2 * δ * 2 ^ n ≤ ∑ x, M x → (1 / 2 + ε) * ∑ x, M x ≤ ∑ x with next M x = f x, M x) :
    ∃ j ≤ T + 1, 1 - δ <
      (#{x | threshold T j (fun l : Fin T =>
        bregmanBoostPredictor f next (2 * δ) ε l.val x) = f x} : ℝ) / 2 ^ n := by
  have hδ'0 : 0 < 2 * δ := by positivity
  have hδ'1 : 2 * δ ≤ 1 := by linarith
  have hround : ∀ t < T, (1 / 2 + ε) * ∑ x, bregmanBoostMeasure f next (2 * δ) ε t x ≤
      ∑ x with bregmanBoostPredictor f next (2 * δ) ε t x = f x,
        bregmanBoostMeasure f next (2 * δ) ε t x := fun t _ =>
    horacle (bregmanBoostMeasure f next (2 * δ) ε t)
      (bregmanBoostMeasure_mem_Icc f next hδ'0 hδ'1 ε t)
      (sum_bregmanBoostMeasure f next hδ'0 hδ'1 ε t).ge
  exact bregmanBoost_exists_threshold_agree_of_avg f next hδ0 hδ1 fun _ hM01 hMmass =>
    bregmanBoost_avg_agree_gt_of_le f next hδ'0 hδ'1 hε hT hround hM01 hMmass

/-- `bregmanBoost_exists_threshold_agree_gt` at the threshold index
`bregmanBoostBestThreshold`. -/
theorem bregmanBoostBestThreshold_agree_gt (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ ε : ℝ} {T : ℕ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) (hT : 2 * Real.log (1 / (2 * δ)) < ε ^ 2 * T)
    (horacle : ∀ M : BitString n → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      2 * δ * 2 ^ n ≤ ∑ x, M x → (1 / 2 + ε) * ∑ x, M x ≤ ∑ x with next M x = f x, M x) :
    1 - δ < (#{x | threshold T (bregmanBoostBestThreshold f
      (fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val))
      (fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val x) = f x} : ℝ) / 2 ^ n := by
  obtain ⟨j, hj, hgt⟩ := bregmanBoost_exists_threshold_agree_gt f next hδ0 hδ1 hε hT horacle
  refine lt_of_lt_of_le hgt ?_
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (le_card_eq_bregmanBoostBestThreshold f _ hj)) (by positivity)

/-- **Boosting dichotomy** (non-uniform): given a map `next` that, whenever a `2 δ`-dense measure
`M` fails to be hard-core against size `s` with advantage `ε`, returns a circuit `next M` of
complexity at most `s` beating `1 / 2 + ε` on `M`, the first `T` round measures of
Bregman-projected smooth boosting (`2 log (1 / (2 δ)) ≤ ε ^ 2 * T`) either include a `2 δ`-dense
`IsHardCoreMeasure`, or the threshold of the `T` round predictors at the index
`bregmanBoostBestThreshold` has complexity at most `T s + (2 + T (2 (T + 2)))` and beats `1 - δ`
overall. -/
theorem exists_isHardCoreMeasure_or_bregmanBoost (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {s T : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) (hT0 : 1 ≤ T) (hT : 2 * Real.log (1 / (2 * δ)) ≤ ε ^ 2 * T)
    (horacle : ∀ M : BitString n → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      2 * δ * 2 ^ n ≤ ∑ x, M x → ¬IsHardCoreMeasure f s (2 * δ) ε M →
      complexity interpretation (single (next M)) ≤ s ∧
        (1 / 2 + ε) * ∑ x, M x < ∑ x with next M x = f x, M x) :
    (∃ t < T, IsHardCoreMeasure f s (2 * δ) ε (bregmanBoostMeasure f next (2 * δ) ε t)) ∨
      let j := bregmanBoostBestThreshold f
        (fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val)
      let g : BooleanFunction n := fun x =>
        threshold T j fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val x
      j ≤ T + 1 ∧ complexity interpretation (single g) ≤ T * s + (2 + T * (2 * (T + 2))) ∧
        1 - δ < (#{x | g x = f x} : ℝ) / 2 ^ n := by
  by_cases hhc : ∃ t < T, IsHardCoreMeasure f s (2 * δ) ε (bregmanBoostMeasure f next (2 * δ) ε t)
  · exact Or.inl hhc
  · refine Or.inr ?_
    push Not at hhc
    exact bregmanBoost_threshold_of_round_spec f next hδ0 hδ1 hε hT0 hT fun t ht =>
      horacle _ (bregmanBoostMeasure_mem_Icc f next (by positivity) (by linarith) ε t)
        (sum_bregmanBoostMeasure f next (by positivity) (by linarith) ε t).ge (hhc t ht)

/-! ### Explicit tightness of density `2 δ` (factor-of-`2` optimality) -/

/-- The number of `m`-bit strings whose `BitString.equivFin m` index is strictly below `r`. -/
private theorem card_bitString_equivFin_lt (m r : ℕ) (hr : r ≤ 2 ^ m) :
    #{u : BitString m | (BitString.equivFin m u : ℕ) < r} = r := by
  have heq : #{u : BitString m | (BitString.equivFin m u : ℕ) < r} =
      #{j : Fin (2 ^ m) | j.val < r} :=
    card_equiv (BitString.equivFin m) fun _ => by simp
  rw [heq]
  have hset : (univ.filter fun j : Fin (2 ^ m) => j.val < r) =
      (Finset.range r).attachFin (fun _ hk => lt_of_lt_of_le (mem_range.mp hk) hr) := by
    ext j
    simp [mem_range]
  rw [hset, card_attachFin, card_range]

/-- Explicit subcube-parity function on `m + (2 * S + 2)` bits: equals the parity of the last
`2 * S + 2` bits on the `r * 2 ^ (2 * S + 2)` inputs whose `m`-bit prefix is `< r`, and `false`
outside. -/
@[expose] def subcubeParityWitness (m S r : ℕ) : BooleanFunction (m + (2 * S + 2)) :=
  fun x =>
    if (BitString.equivFin m (BitString.fstBits x) : ℕ) < r then
      parity (2 * S + 2) (BitString.sndBits x)
    else false

/-- Any Boolean function invariant under flipping a suffix coordinate `k` disagrees with
`subcubeParityWitness m S r` on exactly `r * 2 ^ (2 * S + 1)` inputs inside the active subcube. -/
private theorem card_subcubeParityWitness_disagree_of_flip_inv (m S r : ℕ) (hr : r ≤ 2 ^ m)
    {g : BooleanFunction (m + (2 * S + 2))} (k : Fin (2 * S + 2))
    (hflip_g : ∀ x, g (Function.update x (Fin.natAdd m k) (!(x (Fin.natAdd m k)))) = g x) :
    #{x : BitString (m + (2 * S + 2)) |
        (BitString.equivFin m (BitString.fstBits x) : ℕ) < r ∧
        g x ≠ subcubeParityWitness m S r x} = r * 2 ^ (2 * S + 1) := by
  let flip (x : BitString (m + (2 * S + 2))) : BitString (m + (2 * S + 2)) :=
    Function.update x (Fin.natAdd m k) (!(x (Fin.natAdd m k)))
  have hflip_invol : ∀ x, flip (flip x) = x := fun x => by
    funext i
    dsimp only [flip]
    by_cases hi : i = Fin.natAdd m k
    · subst hi
      simp
    · simp [hi]
  have hflip_fst : ∀ x, BitString.fstBits (flip x) = BitString.fstBits x := fun x => by
    funext i
    simp only [BitString.fstBits_apply, flip]
    refine Function.update_of_ne ?_ _ _
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  have hflip_parity : ∀ x,
      parity (2 * S + 2) (BitString.sndBits (flip x)) =
        !(parity (2 * S + 2) (BitString.sndBits x)) := fun x => by
    have hsnd : BitString.sndBits (flip x) =
        Function.update (BitString.sndBits x) k (!(BitString.sndBits x k)) := by
      funext i
      simp only [BitString.sndBits_apply, flip]
      by_cases hi : i = k
      · subst hi
        simp
      · have hne : Fin.natAdd m i ≠ Fin.natAdd m k := fun h =>
          hi (Fin.ext (by
            simp only [Fin.ext_iff, Fin.val_natAdd] at h
            omega))
        rw [Function.update_of_ne hne, Function.update_of_ne hi]
        exact (BitString.sndBits_apply x i).symm
    rw [hsnd, parity_update_not]
  let E : Finset (BitString (m + (2 * S + 2))) :=
    univ.filter fun x => (BitString.equivFin m (BitString.fstBits x) : ℕ) < r
  have hE_card : E.card = r * 2 ^ (2 * S + 2) := by
    have hbij : E.card = #{p : BitString m × BitString (2 * S + 2) |
        (BitString.equivFin m p.1 : ℕ) < r} :=
      card_equiv (Fin.appendEquiv m (2 * S + 2)).symm fun x => by simp [E, BitString.fstBits]
    have hprod : (univ.filter fun p : BitString m × BitString (2 * S + 2) =>
        (BitString.equivFin m p.1 : ℕ) < r) =
        (univ.filter fun u : BitString m => (BitString.equivFin m u : ℕ) < r) ×ˢ univ := by
      ext p
      simp
    rw [hbij, hprod, card_product, card_univ, BitString.card, card_bitString_equivFin_lt m r hr]
  have hflip_step : ∀ {x}, x ∈ E →
      flip x ∈ E ∧
        (g (flip x) = subcubeParityWitness m S r (flip x) ↔
          g x ≠ subcubeParityWitness m S r x) := fun {x} hxE => by
    have hxE' : (BitString.equivFin m (BitString.fstBits x) : ℕ) < r := (mem_filter.mp hxE).2
    refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [hflip_fst]
      exact hxE'
    · rw [hflip_g x]
      simp only [subcubeParityWitness, hflip_fst, hxE', ↓reduceIte, hflip_parity]
      cases g x <;> cases parity (2 * S + 2) (BitString.sndBits x) <;> decide
  have hbij : #{x ∈ E | g x ≠ subcubeParityWitness m S r x} =
      #{x ∈ E | g x = subcubeParityWitness m S r x} :=
    card_bij (fun x _ => flip x)
      (fun x hx => by
        obtain ⟨hxE, hne⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(hflip_step hxE).1, (hflip_step hxE).2.mpr hne⟩)
      (fun x₁ _ x₂ _ h => by simpa [hflip_invol] using congrArg flip h)
      (fun y hy => by
        obtain ⟨hyE, heq⟩ := mem_filter.mp hy
        refine ⟨flip y, mem_filter.mpr ⟨(hflip_step hyE).1, ?_⟩, hflip_invol y⟩
        intro hbad
        exact ((hflip_step hyE).2.mp hbad) heq)
  have hsplitE := card_filter_add_card_filter_not (s := E)
    (fun x => g x = subcubeParityWitness m S r x)
  have hE2 : E.card = 2 * (r * 2 ^ (2 * S + 1)) := by
    rw [hE_card, show 2 * S + 2 = (2 * S + 1) + 1 by omega, pow_succ]
    ring
  have hfilt_eq : #{x : BitString (m + (2 * S + 2)) |
      (BitString.equivFin m (BitString.fstBits x) : ℕ) < r ∧
      g x ≠ subcubeParityWitness m S r x} = #{x ∈ E | g x ≠ subcubeParityWitness m S r x} := by
    congr 1
    ext x
    simp [E]
  simp only [ne_eq] at hbij hfilt_eq ⊢
  rw [hfilt_eq]
  omega

/-- `subcubeParityWitness m S r` is `(r / 2 ^ (m + 1))`-hard against De Morgan circuits of size at
most `S`: each such circuit agrees with it on at most a `1 - r / 2 ^ (m + 1)` fraction of inputs. -/
theorem card_eq_subcubeParityWitness_le (m S r : ℕ) (hr : r ≤ 2 ^ m)
    {g : BooleanFunction (m + (2 * S + 2))}
    (hg : complexity Boolean.interpretation (single g) ≤ S) :
    (#{x | g x = subcubeParityWitness m S r x} : ℝ) / 2 ^ (m + (2 * S + 2)) ≤
      1 - (r : ℝ) / 2 ^ (m + 1) := by
  obtain ⟨c, hc, hcsize⟩ := exists_computes_size_eq_complexity (I := Boolean.interpretation)
    (f := single g)
  have hfan : c.FanInAtMost 2 := Circuit.fanInAtMost_of_arity_le (fun op => by
    cases op <;> simp) c
  have hvars : c.inputSupport.card ≤ S + 1 := by
    have h := c.card_inputSupport_le_size hfan
    omega
  let suff : Finset (Fin (m + (2 * S + 2))) :=
    univ.image (Fin.natAdd m : Fin (2 * S + 2) → Fin (m + (2 * S + 2)))
  have hsuff_card : suff.card = 2 * S + 2 := by
    have hinj : Function.Injective (Fin.natAdd m : Fin (2 * S + 2) → Fin (m + (2 * S + 2))) :=
      fun _ _ h => Fin.ext (by simp only [Fin.ext_iff, Fin.val_natAdd] at h; omega)
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hmiss : (suff \ c.inputSupport).Nonempty := by
    rw [← card_pos]
    have hs := card_sdiff_add_card_inter suff c.inputSupport
    have hinter : (suff ∩ c.inputSupport).card ≤ c.inputSupport.card :=
      card_le_card inter_subset_right
    omega
  obtain ⟨kfull, hkfull⟩ := hmiss
  rw [mem_sdiff, mem_image] at hkfull
  obtain ⟨⟨k, _, rfl⟩, hk_not⟩ := hkfull
  have hflip_g : ∀ x, g (Function.update x (Fin.natAdd m k) (!(x (Fin.natAdd m k)))) = g x :=
    fun x => by
      have hdep := hc.dependsOn (x := Function.update x (Fin.natAdd m k) (!(x (Fin.natAdd m k))))
        (y := x) fun i hi => by
          have hne : i ≠ Fin.natAdd m k := fun h => hk_not (h ▸ hi)
          simp [hne]
      exact congrFun hdep 0
  have hdisagree_E := card_subcubeParityWitness_disagree_of_flip_inv m S r hr k hflip_g
  have hagree_tot : #{x | g x = subcubeParityWitness m S r x} ≤
      2 ^ (m + (2 * S + 2)) - r * 2 ^ (2 * S + 1) := by
    have hsub : r * 2 ^ (2 * S + 1) ≤ #{x | g x ≠ subcubeParityWitness m S r x} := by
      rw [← hdisagree_E]
      exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩
    have hsplit := card_filter_add_card_filter_not (s := univ)
      (fun x : BitString (m + (2 * S + 2)) => g x = subcubeParityWitness m S r x)
    simp only [card_univ, BitString.card] at hsplit
    simp only [ne_eq] at hsub
    omega
  have hN_pos : (0 : ℝ) < 2 ^ (m + (2 * S + 2)) := by positivity
  rw [div_le_iff₀ hN_pos]
  have hsub : r * 2 ^ (2 * S + 1) ≤ 2 ^ (m + (2 * S + 2)) := by
    calc r * 2 ^ (2 * S + 1) ≤ 2 ^ m * 2 ^ (2 * S + 1) := Nat.mul_le_mul_right _ hr
      _ ≤ 2 ^ m * 2 ^ (2 * S + 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (by omega))
      _ = 2 ^ (m + (2 * S + 2)) := (pow_add 2 _ _).symm
  have hreal : (#{x | g x = subcubeParityWitness m S r x} : ℝ) ≤
      (2 ^ (m + (2 * S + 2)) : ℝ) - (r : ℝ) * 2 ^ (2 * S + 1) := by
    have hcast : (#{x | g x = subcubeParityWitness m S r x} : ℝ) ≤
        ((2 ^ (m + (2 * S + 2)) - r * 2 ^ (2 * S + 1) : ℕ) : ℝ) := by
      exact_mod_cast hagree_tot
    rw [Nat.cast_sub hsub] at hcast
    push_cast at hcast
    exact hcast
  have hid : (1 - (r : ℝ) / 2 ^ (m + 1)) * 2 ^ (m + (2 * S + 2)) =
      (2 ^ (m + (2 * S + 2)) : ℝ) - (r : ℝ) * 2 ^ (2 * S + 1) := by
    rw [sub_mul, one_mul, pow_add 2 m (2 * S + 2), pow_add 2 m 1,
      show 2 * S + 2 = (2 * S + 1) + 1 by omega, pow_succ 2 (2 * S + 1)]
    field_simp
  linarith

/-- `subcubeParityWitness m S r` admits NO hard-core measure of density `δ' > 2 * (r / 2 ^ (m + 1))`
against any circuit size `s ≥ 1` with advantage `ε < (δ' - 2 * (r / 2 ^ (m + 1))) / (2 * δ')`:
the constant circuit `fun _ => false` (complexity `1`) agrees on at least `1 - δ / δ'`. -/
theorem not_isHardCoreMeasure_subcubeParityWitness (m S r : ℕ) (hr : r ≤ 2 ^ m) {s : ℕ}
    (hs : 1 ≤ s) {δ' ε : ℝ} (hδ' : 2 * ((r : ℝ) / 2 ^ (m + 1)) < δ')
    (hε : ε < (δ' - 2 * ((r : ℝ) / 2 ^ (m + 1))) / (2 * δ'))
    (M : BitString (m + (2 * S + 2)) → ℝ) :
    ¬IsHardCoreMeasure (subcubeParityWitness m S r) s δ' ε M := by
  intro hM
  have hδ'pos : 0 < δ' := lt_of_le_of_lt (by positivity) hδ'
  have hN : (0 : ℝ) < 2 ^ (m + (2 * S + 2)) := by positivity
  let E_true : Finset (BitString (m + (2 * S + 2))) :=
    univ.filter fun x => subcubeParityWitness m S r x = true
  have hE_true_card : E_true.card = r * 2 ^ (2 * S + 1) := by
    have hbij : E_true.card = #{p : BitString m × BitString (2 * S + 2) |
        (BitString.equivFin m p.1 : ℕ) < r ∧ parity (2 * S + 2) p.2 = true} := by
      refine card_equiv (Fin.appendEquiv m (2 * S + 2)).symm fun x => ?_
      simp only [E_true, mem_filter, mem_univ, true_and, subcubeParityWitness, BitString.fstBits,
        BitString.sndBits, Fin.appendEquiv_symm_apply]
      split_ifs with hx <;> simp [hx]
    rw [hbij, show (univ.filter fun p : BitString m × BitString (2 * S + 2) =>
        (BitString.equivFin m p.1 : ℕ) < r ∧ parity (2 * S + 2) p.2 = true) =
        (univ.filter fun u : BitString m => (BitString.equivFin m u : ℕ) < r) ×ˢ
          (univ.filter fun v : BitString (2 * S + 2) => parity (2 * S + 2) v = true) by
      ext p; simp]
    rw [card_product, card_bitString_equivFin_lt m r hr]
    have hv_card : #{v : BitString (2 * S + 2) | parity (2 * S + 2) v = true} =
        2 ^ (2 * S + 1) := by
      simpa only [show 2 * S + 2 - 1 = 2 * S + 1 by omega] using
        card_filter_parity_eq_true (n := 2 * S + 2) (by omega)
    rw [hv_card]
  have hconst :
      complexity Boolean.interpretation (single (fun _ : BitString (m + (2 * S + 2)) => false)) ≤
        s := by
    let cConst : Circuit Boolean.signature (m + (2 * S + 2)) 1 :=
      { size := 1
        program := Program.empty.gate ⟨.const false, Fin.elim0⟩
        outputs := fun _ => .gate 0 }
    refine complexity_le_iff.mpr ⟨cConst, ?_, hs⟩
    rw [Circuit.computes_single_iff]
    intro x
    rfl
  have hagree := hM.sum_agree_le (fun _ => false) hconst
  have hsplit : ∑ x, M x = (∑ x with (fun _ => false) x = subcubeParityWitness m S r x, M x) +
      ∑ x ∈ E_true, M x := by
    have h1 := sum_filter_add_sum_filter_not univ
      (fun x => (fun _ : BitString (m + (2 * S + 2)) => false) x = subcubeParityWitness m S r x)
      M
    have ht : (univ.filter fun x =>
        ¬(fun _ : BitString (m + (2 * S + 2)) => false) x = subcubeParityWitness m S r x) =
        E_true := by
      ext x
      simp only [E_true, mem_filter, mem_univ, true_and]
      cases subcubeParityWitness m S r x <;> simp
    rw [ht] at h1
    exact h1.symm
  have hE_mass : ∑ x ∈ E_true, M x ≤ (r : ℝ) * 2 ^ (2 * S + 1) := by
    calc ∑ x ∈ E_true, M x ≤ ∑ _x ∈ E_true, (1 : ℝ) := sum_le_sum fun x _ => (hM.mem_Icc x).2
      _ = (E_true.card : ℝ) := by simp
      _ = (r : ℝ) * 2 ^ (2 * S + 1) := by exact_mod_cast hE_true_card
  have hdelta_eq :
      (r : ℝ) * 2 ^ (2 * S + 1) = ((r : ℝ) / 2 ^ (m + 1)) * 2 ^ (m + (2 * S + 2)) := by
    rw [pow_add 2 m (2 * S + 2), pow_add 2 m 1,
      show 2 * S + 2 = (2 * S + 1) + 1 by omega, pow_succ 2 (2 * S + 1)]
    field_simp
  have hsum_ge : δ' * 2 ^ (m + (2 * S + 2)) ≤ ∑ x, M x := hM.mul_two_pow_le_sum
  have hS_pos : 0 < ∑ x, M x := lt_of_lt_of_le (mul_pos hδ'pos hN) hsum_ge
  have hbound : ∑ x, M x - (r : ℝ) * 2 ^ (2 * S + 1) ≤ (1 / 2 + ε) * ∑ x, M x := by linarith
  have hcomb : ((1 / 2 - ε) * δ') * 2 ^ (m + (2 * S + 2)) ≤
      ((r : ℝ) / 2 ^ (m + 1)) * 2 ^ (m + (2 * S + 2)) := by
    have hdiff : (1 / 2 - ε) * ∑ x, M x ≤ (r : ℝ) * 2 ^ (2 * S + 1) := by linarith
    have h0le : 0 ≤ 1 / 2 - ε := by
      have : (δ' - 2 * ((r : ℝ) / 2 ^ (m + 1))) / (2 * δ') ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show 0 ≤ (r : ℝ) / 2 ^ (m + 1) by positivity]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_ge h0le
    linarith [hdelta_eq]
  have hdiv := le_of_mul_le_mul_right hcomb hN
  rw [lt_div_iff₀ (by positivity)] at hε
  nlinarith

/-- **Information-theoretic tightness of density `2 δ`** ([Holenstein2005], Lemma 2.1): for every
circuit size `S : ℕ`, every hardness `0 < δ ≤ 1 / 2`, every target density `δ' > 2 * δ`, and every
advantage `ε < (δ' - 2 * δ) / (2 * δ')`, there exists `n : ℕ` and an explicit Boolean function
`f : BooleanFunction n` (`subcubeParityWitness`) that is `δ`-hard against circuits of size `S` yet
admits **no** hard-core measure of density `δ'` even against size-`1` circuits with
advantage `ε`. -/
theorem exists_hard_not_isHardCoreMeasure_gt_two_mul (S : ℕ) {δ δ' ε : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hδ' : 2 * δ < δ') (hε : ε < (δ' - 2 * δ) / (2 * δ')) :
    ∃ n : ℕ, ∃ f : BooleanFunction n,
      (∀ g : BooleanFunction n, complexity Boolean.interpretation (single g) ≤ S →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ) ∧
      ∀ s : ℕ, 1 ≤ s → ¬∃ M, IsHardCoreMeasure f s δ' ε M := by
  by_cases hhalf : δ = 1 / 2
  · subst hhalf
    refine ⟨0 + (2 * S + 2), subcubeParityWitness 0 S 1, fun g hg => ?_, fun s _ ⟨M, hM⟩ => ?_⟩
    · have hle := card_eq_subcubeParityWitness_le 0 S 1 (by decide) hg
      simp only [Nat.cast_one, zero_add, pow_one] at hle
      simpa only [zero_add] using hle
    · have h1 : (2 ^ (0 + (2 * S + 2)) : ℝ) < δ' * 2 ^ (0 + (2 * S + 2)) :=
        lt_mul_of_one_lt_left (by positivity) (by linarith)
      linarith [hM.sum_le, hM.mul_two_pow_le_sum]
  · have hδlt : δ < 1 / 2 := lt_of_le_of_ne hδ1 hhalf
    have hδ'pos : 0 < δ' := by linarith
    have h12ε : 0 < 1 - 2 * ε := by
      have : (δ' - 2 * δ) / (2 * δ') ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have h2δ_lt : 2 * δ < δ' * (1 - 2 * ε) := by
      rw [lt_div_iff₀ (by positivity)] at hε
      nlinarith
    let U : ℝ := min (1 / 2) (min (δ' / 2) (δ' * (1 - 2 * ε) / 2))
    have hδ_lt_U : δ < U := lt_min hδlt (lt_min (by linarith) (by linarith))
    have hgap : 0 < U - δ := sub_pos.mpr hδ_lt_U
    obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one hgap (show (1 / 2 : ℝ) < 1 by norm_num)
    let m : ℕ := m0 + 1
    have hm_gap : (1 : ℝ) / 2 ^ (m + 1) < U - δ := by
      have h1 : (1 : ℝ) / 2 ^ (m + 1) = (1 / 2 : ℝ) ^ (m + 1) := by
        rw [one_div, one_div, ← inv_pow]
      have h2 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m0 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    let r : ℕ := Nat.ceil (δ * 2 ^ (m + 1))
    have hN1 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
    have hδ_le_r : δ ≤ (r : ℝ) / 2 ^ (m + 1) := by
      rw [le_div_iff₀ hN1]
      exact Nat.le_ceil _
    have hr_lt_U : (r : ℝ) / 2 ^ (m + 1) < U := by
      have hceil := Nat.ceil_lt_add_one (mul_nonneg hδ0.le hN1.le)
      have hr_cast : (r : ℝ) < δ * 2 ^ (m + 1) + 1 := hceil
      rw [div_lt_iff₀ hN1] at hm_gap ⊢
      linarith
    have hr_le_2m : r ≤ 2 ^ m := by
      have hhalf' : (r : ℝ) / 2 ^ (m + 1) < 1 / 2 := lt_of_lt_of_le hr_lt_U (min_le_left _ _)
      rw [div_lt_iff₀ hN1, pow_succ 2 m] at hhalf'
      exact_mod_cast (by linarith : (r : ℝ) ≤ 2 ^ m)
    have h2r_lt : 2 * ((r : ℝ) / 2 ^ (m + 1)) < δ' := by
      have hU2 : U ≤ δ' / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hε_r : ε < (δ' - 2 * ((r : ℝ) / 2 ^ (m + 1))) / (2 * δ') := by
      have hU2 : U ≤ δ' * (1 - 2 * ε) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)]
      linarith
    refine ⟨m + (2 * S + 2), subcubeParityWitness m S r, fun g hg => ?_, fun s hs ⟨M, hM⟩ => ?_⟩
    · exact (card_eq_subcubeParityWitness_le m S r hr_le_2m hg).trans (by linarith)
    · exact not_isHardCoreMeasure_subcubeParityWitness m S r hr_le_2m hs h2r_lt hε_r M hM

/-- Set-form corollary of `exists_hard_not_isHardCoreMeasure_gt_two_mul`: density `δ' > 2 δ` is also
impossible for hard-core sets `IsHardCoreSet`. -/
theorem exists_hard_not_isHardCoreSet_gt_two_mul (S : ℕ) {δ δ' ε : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hδ' : 2 * δ < δ') (hε : ε < (δ' - 2 * δ) / (2 * δ')) :
    ∃ n : ℕ, ∃ f : BooleanFunction n,
      (∀ g : BooleanFunction n, complexity Boolean.interpretation (single g) ≤ S →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ) ∧
      ∀ s : ℕ, 1 ≤ s → ¬∃ H, IsHardCoreSet f s δ' ε H := by
  obtain ⟨n, f, hf_hard, hf_not⟩ :=
    exists_hard_not_isHardCoreMeasure_gt_two_mul S hδ0 hδ1 hδ' hε
  refine ⟨n, f, hf_hard, fun s hs ⟨H, hH⟩ => ?_⟩
  exact hf_not s hs ⟨_, isHardCoreSet_iff_isHardCoreMeasure.mp hH⟩

end Cslib.Circuits.Boolean
