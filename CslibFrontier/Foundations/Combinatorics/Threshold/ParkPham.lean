/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.ImprovedSunflower
public import CslibFrontier.Foundations.Combinatorics.SetFamily.RaoEncodingStep
public import CslibFrontier.Init
public import CslibFrontier.Probability.Spread.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Combinatorics.SetFamily.SpreadLemmaAndSunflowerBound
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Valued Park–Pham Kahn–Kalai and FKNP `q`-Spread Threshold Corollaries (`C = 10`)

Bridges the pure-`ℚ`, zero-`Real` `C = 10` coding-fragmentation threshold theorem
(`Cslib.SetFamily.rat_coverCost_sub_le_ratBernProb` in
`CslibFrontier.Foundations.Combinatorics.SetFamily.SpreadLemmaAndSunflowerBound`) to the library's
canonical `ℝ`-valued product-Bernoulli probability (`Cslib.Probability.Spread.productProb`, built
on `Cslib.BitString.bernoulliAverage` in `CslibFrontier.Foundations.BooleanAnalysis.Bernoulli`),
integral `q`-smallness (`Cslib.Probability.Spread.IsSmall`), arbitrary-cost covers (`IsCover`,
`coverCost`), and set-family fractional `q`-spreadness (`IsFractionalSpread`):

1. **Shared vocabulary:** Re-exports `Cslib.SetFamily.upperClosure` as
   `Cslib.Threshold.upperClosure` and uses `Cslib.Probability.Spread.productProb` and
   `Cslib.Probability.Spread.IsSmall` directly rather than defining parallel product-measure or
   smallness notions. Unlike `Cslib.Probability.Spread.IsSpread` (which takes a weight function
   `Finset ι → ℝ` on a `[Fintype ι]` ground set), `IsFractionalSpread q H` packages existence of a
   probability distribution supported on `H : Finset (Finset X)` over an arbitrary ground type `X`
   (directly generalizing `Cslib.IsSpread` via `isFractionalSpread_inv_of_isSpread`).
2. **Real cover-cost threshold (`coverCost_sub_le_productProb`):** Approximating `q, c : ℝ` from
   below in `ℚ` via `exists_rat_btwn` lifts `Cslib.SetFamily.rat_coverCost_sub_le_ratBernProb` to
   arbitrary real `0 ≤ q` and `c : ℝ`:
   `c - 21 / 50 ≤ productProb (min 1 (10 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`.
3. **Sharpened Kahn–Kalai (`C = 20`) & FKNP (`C = 10`) corollaries:**
   - Every `ℓ`-bounded family that is not `q`-small (`¬ Probability.Spread.IsSmall q H`) satisfies
     `1 / 2 < productProb (min 1 (20 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`
     (`Cslib.Threshold.kahnKalai_threshold_le`, after [ParkPham2024, Theorem 1.1] and
     [KahnKalai2007, Conjecture 1]).
   - Every `ℓ`-bounded fractionally `q`-spread family satisfies
     `29 / 50 ≤ productProb (min 1 (10 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`
     (`Cslib.Threshold.spread_threshold_ge`, after [FrankstonKahnNarayananPark2021, Theorem 1.6]),
     and lower-set transference (`BitString.bernoulliAverage_lowerSet_pow_le`) yields
     `1 - (21 / 50) ^ ℓ ≤ productProb α (upperClosure H)`
     (`Cslib.Threshold.productProb_upperClosure_ge_of_iterated_spread`, after
     [AlweissLovettWuZhang2021, Theorem 1.9]).

## Main definitions

* `Cslib.Threshold.IsCover`: cover relation `∀ S ∈ H, ∃ T ∈ G, T ⊆ S` [ParkPham2024, §1].
* `Cslib.Threshold.coverCost`: real `q`-cover cost `∑ T ∈ G, q ^ #T` [ParkPham2024, §1].
* `Cslib.Threshold.IsFractionalSpread`: real distributional `q`-spreadness of a set family
  `H : Finset (Finset X)` over an arbitrary ground type `X`
  [FrankstonKahnNarayananPark2021, §1].

## Main results

* `Cslib.Threshold.isFractionalSpread_inv_of_isSpread`: uniform `κ`-spreadness (`Cslib.IsSpread`)
  implies fractional `κ⁻¹`-spreadness (`IsFractionalSpread`).
* `Cslib.Threshold.productProb_finset_eq_sum_bernoulliSubsetPMF`: equality of
  `Probability.Spread.productProb` on a `Finset (Finset X)` with `Cslib.bernoulliSubsetPMF`.
* `Cslib.Threshold.coverCost_sub_le_productProb`: single-pass `C = 10` real cover-cost threshold
  bound `c - 21 / 50 ≤ productProb (min 1 (10 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`.
* `Cslib.Threshold.kahnKalai_threshold_le`: **Kahn–Kalai conjecture (`C = 20`)** — every `ℓ`-bounded
  family that is not `q`-small (`¬ Probability.Spread.IsSmall q H`) satisfies
  `1 / 2 < productProb (min 1 (20 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`.
* `Cslib.Threshold.one_le_coverCost_of_isFractionalSpread`: every cover of a fractionally `q`-spread
  family has `q`-cost at least `1`.
* `Cslib.Threshold.spread_threshold_ge`: **FKNP `q`-spread threshold theorem (`C = 10`)** — every
  `ℓ`-bounded fractionally `q`-spread family satisfies
  `29 / 50 ≤ productProb (min 1 (10 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`.
* `Cslib.Threshold.productProb_upperClosure_ge_of_iterated_spread`: iterated-layer
  `(α, (21 / 50) ^ ℓ)`-robust threshold bound for `(10 * ℓ * (Nat.log 2 w + 1) / α)`-spread
  families.

## References

* [J. Park, H. T. Pham, *A proof of the Kahn–Kalai conjecture*][ParkPham2024], Theorems 1.1–1.2 and
  Lemma 2.1
* [J. Kahn, G. Kalai, *Thresholds and expectation thresholds*][KahnKalai2007], Conjecture 1
* [K. Frankston, J. Kahn, B. Narayanan, J. Park, *Thresholds versus fractional
  expectation-thresholds*][FrankstonKahnNarayananPark2021], Theorem 1.6
* [R. Alweiss, S. Lovett, K. Wu, J. Zhang, *Improved bounds for the sunflower
  lemma*][AlweissLovettWuZhang2021], Theorem 1.9
-/

public section

namespace Cslib.Threshold

open Finset Cslib.Probability.Spread

export Cslib.SetFamily (upperClosure)

/-! ### Section 1: Cover-cost vocabulary and bridge to `Probability.Spread.productProb` -/

section Definitions

variable {X : Type*}

/-- `G` covers `H` if every member of `H` contains some member of `G` [ParkPham2024, §1]. -/
@[expose] def IsCover (G H : Finset (Finset X)) : Prop :=
  ∀ S ∈ H, ∃ T ∈ G, T ⊆ S

/-- The `q`-cover cost `∑ T ∈ G, q ^ #T` of a cover `G` [ParkPham2024, §1]. -/
@[expose] def coverCost (q : ℝ) (G : Finset (Finset X)) : ℝ :=
  ∑ T ∈ G, q ^ T.card

/-- `H` is fractionally `q`-spread if there is a probability distribution `ν` supported on `H`
assigning total mass at most `q ^ #T` to `{S ∈ H | T ⊆ S}` for every `T ⊆ X`
[FrankstonKahnNarayananPark2021, §1]. Unlike `Cslib.Probability.Spread.IsSpread` (a containment
bound on a weight function over `[Fintype ι]`), this packages existence of a supported distribution
for any finite family `H : Finset (Finset X)` over an arbitrary ground type `X`. -/
@[expose] def IsFractionalSpread [DecidableEq X] (q : ℝ) (H : Finset (Finset X)) : Prop :=
  ∃ ν : Finset X → ℝ, (∀ S, 0 ≤ ν S) ∧ (∑ S ∈ H, ν S = 1) ∧
    ∀ T : Finset X, ∑ S ∈ H.filter (T ⊆ ·), ν S ≤ q ^ T.card

/-- Every nonempty uniform `κ`-spread family (`Cslib.IsSpread κ H`, `0 < κ`) is fractionally
`κ⁻¹`-spread via the uniform distribution `ν(S) = (#H)⁻¹`. -/
theorem isFractionalSpread_inv_of_isSpread [DecidableEq X] {κ : ℝ} {H : Finset (Finset X)}
    (hHne : H.Nonempty) (hκ : 0 < κ) (hsp : Cslib.IsSpread κ H) :
    IsFractionalSpread κ⁻¹ H := by
  have hHpos : (0 : ℝ) < H.card := Nat.cast_pos.mpr hHne.card_pos
  refine ⟨fun _ => (H.card : ℝ)⁻¹, fun _ => by positivity, ?_, fun T => ?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hHpos.ne']
  · rw [Finset.sum_const, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv, div_le_iff₀ hHpos,
      inv_mul_eq_div, le_div_iff₀' (pow_pos hκ T.card)]
    exact hsp T

private def finsetEquivMask [Fintype X] [DecidableEq X] : Finset X ≃ (X → Bool) where
  toFun A x := decide (x ∈ A)
  invFun f := Finset.univ.filter fun x => f x = true
  left_inv A := by ext x; simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq]
  right_inv f := by
    funext x
    cases h : f x <;> simp only [h, mem_filter, mem_univ, true_and, reduceCtorEq, decide_false,
      decide_true]

private theorem productProb_finset_eq_sum [Fintype X] [DecidableEq X]
    (p : ℝ) (F : Finset (Finset X)) :
    productProb p (F : Set (Finset X)) =
      ∑ A ∈ F, p ^ A.card * (1 - p) ^ (Fintype.card X - A.card) := by
  classical
  have hrew :
      productProb p (F : Set (Finset X)) =
        ∑ A : Finset X,
          BitString.bernoulliWeight p (finsetEquivMask A) *
            if A ∈ F then (1 : ℝ) else 0 := by
    unfold productProb BitString.bernoulliAverage
    refine (Fintype.sum_equiv finsetEquivMask _ _ fun A => ?_).symm
    have hfilt : (Finset.univ.filter fun i : X => finsetEquivMask A i = true) = A :=
      finsetEquivMask.left_inv A
    simp only [hfilt, Set.indicator_apply, Finset.mem_coe, Pi.one_apply]
  rw [hrew]
  have hwt (A : Finset X) :
      BitString.bernoulliWeight p (finsetEquivMask A) =
        p ^ A.card * (1 - p) ^ (Fintype.card X - A.card) := by
    rw [BitString.bernoulliWeight_eq_pow_mul_pow]
    have hcard : BitString.weight (finsetEquivMask A) = A.card := by
      unfold BitString.weight
      congr 1
      exact finsetEquivMask.left_inv A
    rw [hcard]
  simp only [hwt, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]

/-- On `p ∈ [0, 1]`, `Probability.Spread.productProb p F` agrees with the total
`Cslib.bernoulliSubsetPMF` probability of `F`. -/
theorem productProb_finset_eq_sum_bernoulliSubsetPMF [Fintype X] [DecidableEq X]
    (p : Set.Icc (0 : ℝ) 1) (F : Finset (Finset X)) :
    productProb (p : ℝ) (F : Set (Finset X)) =
      ∑ A ∈ F, (Cslib.bernoulliSubsetPMF p A).toReal := by
  rw [productProb_finset_eq_sum]
  exact Finset.sum_congr rfl fun A _ => (Cslib.bernoulliSubsetPMF_apply p A).symm

private theorem isUpperSet_upperClosure [Fintype X] [DecidableEq X] (H : Finset (Finset X)) :
    IsUpperSet (upperClosure H : Set (Finset X)) := by
  intro A B hAB hA
  obtain ⟨S, hS, hSA⟩ := (Finset.mem_filter.mp hA).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hS, hSA.trans hAB⟩

private theorem productProb_upperClosure_mono [Fintype X] [DecidableEq X] (H : Finset (Finset X))
    {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hle : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) :
    productProb p₁ (upperClosure H : Set (Finset X)) ≤
      productProb p₂ (upperClosure H : Set (Finset X)) :=
  theta_mono hp₁ hle hp₂ (isUpperSet_upperClosure H) univ

private theorem productProb_ratCast [Fintype X] [DecidableEq X]
    (p : ℚ) (F : Finset (Finset X)) :
    productProb (p : ℝ) (F : Set (Finset X)) = (Cslib.SetFamily.ratBernProb p F : ℝ) := by
  rw [productProb_finset_eq_sum]
  simp only [Cslib.SetFamily.ratBernProb]
  push_cast
  rfl

private theorem productProb_univ [Fintype X] [DecidableEq X] (p : ℝ) :
    productProb p ((Finset.univ : Finset (Finset X)) : Set (Finset X)) = 1 := by
  classical
  simpa only [productProb, Finset.coe_univ, Set.indicator_univ, Pi.one_apply] using
    BitString.bernoulliAverage_const (ι := X) p 1

end Definitions

/-! ### Section 2: Real-valued `C = 10` threshold corollaries via rational approximation -/

section RealThresholds

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem one_sub_mul_mul_one_add_pow_le {η : ℝ} (hη0 : 0 ≤ η) :
    ∀ ℓ : ℕ, (ℓ : ℝ) * η ≤ 1 → (1 - (ℓ : ℝ) * η) * (1 + η) ^ ℓ ≤ 1
  | 0, _ => by simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one, le_refl]
  | ℓ + 1, hle => by
    have hle' : (ℓ : ℝ) * η ≤ 1 := by cast_linarith
    have ih := one_sub_mul_mul_one_add_pow_le hη0 ℓ hle'
    have hstep : (1 - ((ℓ + 1 : ℕ) : ℝ) * η) * (1 + η) ≤ 1 - (ℓ : ℝ) * η := by
      have hdiff : 1 - (ℓ : ℝ) * η - (1 - ((ℓ + 1 : ℕ) : ℝ) * η) * (1 + η) =
          ((ℓ : ℝ) + 1) * η ^ 2 := by
        push_cast
        ring
      have hnn : 0 ≤ ((ℓ : ℝ) + 1) * η ^ 2 := by positivity
      linarith
    calc
      (1 - ((ℓ + 1 : ℕ) : ℝ) * η) * (1 + η) ^ (ℓ + 1)
        = ((1 - ((ℓ + 1 : ℕ) : ℝ) * η) * (1 + η)) * (1 + η) ^ ℓ := by rw [pow_succ']; ring
      _ ≤ (1 - (ℓ : ℝ) * η) * (1 + η) ^ ℓ := mul_le_mul_of_nonneg_right hstep (by positivity)
      _ ≤ 1 := ih

private theorem coverCost_le_productProb_of_empty_mem {H : Finset (Finset X)}
    (hemp : (∅ : Finset X) ∈ H) {p q c : ℝ}
    (hc : ∀ G, IsCover G H → c ≤ coverCost q G) :
    c - 21 / 50 ≤ productProb p (upperClosure H : Set (Finset X)) := by
  have huniv : upperClosure H = Finset.univ := by
    ext A
    simp only [upperClosure, mem_filter, mem_univ, true_and, iff_true]
    exact ⟨∅, hemp, empty_subset A⟩
  have hc1 : c ≤ 1 := by
    have := hc {∅} (fun _ _ => ⟨∅, mem_singleton_self _, empty_subset _⟩)
    simpa only [coverCost, sum_singleton, card_empty, pow_zero] using this
  rw [huniv, productProb_univ]
  linarith

omit [Fintype X] [DecidableEq X] in
private theorem exists_rat_coverCost_approx {ℓ : ℕ} {H : Finset (Finset X)}
    (hHℓ : ∀ S ∈ H, S.card ≤ ℓ) (hℓpos : 0 < ℓ) {q c : ℝ} (hqpos : 0 < q) (hc_pos : 0 < c)
    (hc : ∀ G, IsCover G H → c ≤ coverCost q G) {c₁ : ℚ} (hc₁_pos : 0 < (c₁ : ℝ))
    (hc₁_lt : (c₁ : ℝ) < c) :
    ∃ q₀ : ℚ, 0 ≤ q₀ ∧ (q₀ : ℝ) < q ∧
      ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) → c₁ ≤ ∑ T ∈ G, q₀ ^ T.card := by
  classical
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓpos
  set η : ℝ := (c - (c₁ : ℝ)) / (2 * c * (ℓ : ℝ))
  have hη_pos : 0 < η := div_pos (by linarith) (by positivity)
  set r₀ : ℝ := 1 + η
  have hr₀_gt1 : 1 < r₀ := by dsimp only [r₀]; linarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hℓη : (ℓ : ℝ) * η = (c - (c₁ : ℝ)) / (2 * c) := by
    dsimp only [η]
    field_simp [hc_pos.ne', hℓ_pos.ne']
  have hℓη_le1 : (ℓ : ℝ) * η ≤ 1 := by
    rw [hℓη]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hbern_inv := one_sub_mul_mul_one_add_pow_le hη_pos.le ℓ hℓη_le1
  have hc₁_le_c_sub : (c₁ : ℝ) ≤ c * (1 - (ℓ : ℝ) * η) := by
    rw [hℓη]
    have heq : c * (1 - (c - (c₁ : ℝ)) / (2 * c)) = (c + (c₁ : ℝ)) / 2 := by
      field_simp [hc_pos.ne']
      ring
    rw [heq]
    linarith
  have hc₁_mul_r : (c₁ : ℝ) * r₀ ^ ℓ ≤ c := by
    calc
      (c₁ : ℝ) * r₀ ^ ℓ ≤ (c * (1 - (ℓ : ℝ) * η)) * r₀ ^ ℓ :=
        mul_le_mul_of_nonneg_right hc₁_le_c_sub (by positivity)
      _ = c * ((1 - (ℓ : ℝ) * η) * (1 + η) ^ ℓ) := by dsimp only [r₀]; ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hbern_inv hc_pos.le
      _ = c := mul_one c
  obtain ⟨q₀, hq₀_lo, hq₀_hi⟩ := exists_rat_btwn (div_lt_self hqpos hr₀_gt1)
  have hq₀_pos_r : 0 < (q₀ : ℝ) := (div_pos hqpos hr₀_pos).trans hq₀_lo
  have hq_le_mul : q ≤ r₀ * (q₀ : ℝ) :=
    mul_comm (q₀ : ℝ) r₀ ▸ ((div_lt_iff₀ hr₀_pos).mp hq₀_lo).le
  refine ⟨q₀, Rat.cast_nonneg.mp hq₀_pos_r.le, hq₀_hi, fun G hG => ?_⟩
  set G' : Finset (Finset X) := G.filter fun T => ∃ S ∈ H, T ⊆ S
  have hG'cov : IsCover G' H := fun S hS => by
    obtain ⟨T, hTG, hTS⟩ := hG S hS
    exact ⟨T, mem_filter.mpr ⟨hTG, S, hS, hTS⟩, hTS⟩
  have hG'cost : coverCost q G' ≤ r₀ ^ ℓ * coverCost (q₀ : ℝ) G := by
    have h1 : coverCost q G' ≤ r₀ ^ ℓ * coverCost (q₀ : ℝ) G' := by
      unfold coverCost
      rw [mul_sum]
      refine sum_le_sum fun T hT => ?_
      obtain ⟨_, S, hSH, hTS⟩ := mem_filter.mp hT
      have hTℓ : T.card ≤ ℓ := (card_le_card hTS).trans (hHℓ S hSH)
      calc
        q ^ T.card ≤ (r₀ * (q₀ : ℝ)) ^ T.card := pow_le_pow_left₀ hqpos.le hq_le_mul T.card
        _ = r₀ ^ T.card * (q₀ : ℝ) ^ T.card := mul_pow _ _ _
        _ ≤ r₀ ^ ℓ * (q₀ : ℝ) ^ T.card :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr₀_gt1.le hTℓ) (by positivity)
    have h2 : coverCost (q₀ : ℝ) G' ≤ coverCost (q₀ : ℝ) G :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ G) fun _ _ _ => by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hmul_le : r₀ ^ ℓ * (c₁ : ℝ) ≤ r₀ ^ ℓ * coverCost (q₀ : ℝ) G :=
    calc
      r₀ ^ ℓ * (c₁ : ℝ) = (c₁ : ℝ) * r₀ ^ ℓ := mul_comm _ _
      _ ≤ c := hc₁_mul_r
      _ ≤ coverCost q G' := hc G' hG'cov
      _ ≤ r₀ ^ ℓ * coverCost (q₀ : ℝ) G := hG'cost
  have hreal_le : (c₁ : ℝ) ≤ coverCost (q₀ : ℝ) G :=
    le_of_mul_le_mul_left hmul_le (pow_pos hr₀_pos ℓ)
  have hcast : coverCost (q₀ : ℝ) G = ((∑ T ∈ G, q₀ ^ T.card : ℚ) : ℝ) := by
    unfold coverCost
    push_cast
    rfl
  exact Rat.cast_le.mp (hcast ▸ hreal_le)

/-- **Single-pass `C = 10` real cover-cost threshold theorem** (after [ParkPham2024, Theorem 1.1
and Lemma 2.1], lifted from `Cslib.SetFamily.rat_coverCost_sub_le_ratBernProb`): for every
`ℓ`-bounded family `H : Finset (Finset X)`, every `0 ≤ q`, and every cover-cost lower bound `c`,
`c - 21 / 50 ≤ productProb (min 1 (10 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`. -/
theorem coverCost_sub_le_productProb {ℓ : ℕ} {H : Finset (Finset X)}
    (hHℓ : ∀ S ∈ H, S.card ≤ ℓ) {q c : ℝ} (hq0 : 0 ≤ q)
    (hc : ∀ G, IsCover G H → c ≤ coverCost q G) :
    c - 21 / 50 ≤
      productProb (min 1 (10 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) * q))
        (upperClosure H : Set (Finset X)) := by
  set pStar : ℝ := min 1 (10 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) * q)
  have hpStar0 : 0 ≤ pStar := le_min zero_le_one (by positivity)
  have hpStar1 : pStar ≤ 1 := min_le_left _ _
  have hmeas_nn : 0 ≤ productProb pStar (upperClosure H : Set (Finset X)) :=
    productProb_nonneg hpStar0 hpStar1 _
  by_cases hc_low : c ≤ 21 / 50
  · linarith
  have hc_gt : 21 / 50 < c := lt_of_not_ge hc_low
  have hc_pos : 0 < c := by linarith
  have hHne : H.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : c ≤ 0 := by
      simpa only [coverCost, sum_empty] using
        hc ∅ (fun _ h => absurd (hemp ▸ h) (notMem_empty _))
    linarith
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · obtain ⟨S, hS⟩ := hHne
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hHℓ S hS))
    exact coverCost_le_productProb_of_empty_mem (hS0 ▸ hS) hc
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · have hempH : (∅ : Finset X) ∈ H := by
      by_contra h0
      have hcost0 : coverCost 0 H = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        have hne : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp
          fun h => h0 (h ▸ hS))
        exact zero_pow hne
      have := (hc H fun S hS => ⟨S, hS, Subset.rfl⟩).trans_eq hcost0
      linarith
    exact coverCost_le_productProb_of_empty_mem hempH hc
  by_contra hlt_meas
  have hlt' : productProb pStar (upperClosure H : Set (Finset X)) < c - 21 / 50 :=
    lt_of_not_ge hlt_meas
  set δ : ℝ := (c - 21 / 50 - productProb pStar (upperClosure H : Set (Finset X))) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨c₁, hc₁_lo, hc₁_hi⟩ := exists_rat_btwn (max_lt hc_gt (by linarith : c - δ < c))
  have hc₁_gt_del : c - δ < (c₁ : ℝ) := (le_max_right _ _).trans_lt hc₁_lo
  have hc₁_pos : 0 < (c₁ : ℝ) := by
    have : (21 / 50 : ℝ) < (c₁ : ℝ) := (le_max_left _ _).trans_lt hc₁_lo
    linarith
  obtain ⟨q₀, hq₀_nn, hq₀_hi, hcov_q₀⟩ :=
    exists_rat_coverCost_approx hHℓ hℓpos hqpos hc_pos hc hc₁_pos hc₁_hi
  have hrat := Cslib.SetFamily.rat_coverCost_sub_le_ratBernProb hHℓ hq₀_nn hcov_q₀
  set p₀ : ℚ := min 1 (10 * ((Nat.log 2 ℓ + 1 : ℕ) : ℚ) * q₀)
  have hp₀0 : 0 ≤ (p₀ : ℝ) := by
    have : (0 : ℚ) ≤ p₀ := le_min zero_le_one (by positivity)
    exact_mod_cast this
  have hp₀_le_star : (p₀ : ℝ) ≤ pStar := by
    have hcast : (p₀ : ℝ) = min 1 (10 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) * (q₀ : ℝ)) := by
      simp only [p₀]
      push_cast
      rfl
    rw [hcast]
    exact min_le_min_left 1 (mul_le_mul_of_nonneg_left hq₀_hi.le (by positivity))
  have hrat_r : (c₁ : ℝ) - 21 / 50 ≤ productProb (p₀ : ℝ) (upperClosure H : Set (Finset X)) := by
    rw [productProb_ratCast]
    have h1 : (((c₁ - 21 / 50 : ℚ) : ℝ)) ≤
        (Cslib.SetFamily.ratBernProb p₀ (upperClosure H) : ℝ) := Rat.cast_le.mpr hrat
    push_cast at h1
    exact h1
  have hmono := productProb_upperClosure_mono H hp₀0 hp₀_le_star hpStar1
  dsimp only [δ] at hc₁_gt_del hδ
  linarith

omit [Fintype X] [DecidableEq X] in
private theorem one_le_coverCost_two_mul_of_not_isSmall {H : Finset (Finset X)} {q : ℝ}
    (hq0 : 0 ≤ q) (hnot : ¬ IsSmall q (H : Set (Finset X)))
    {G : Finset (Finset X)} (hG : IsCover G H) :
    (1 : ℝ) ≤ coverCost (2 * q) G := by
  by_cases hemp : (∅ : Finset X) ∈ G
  · exact (by simp : (1 : ℝ) ≤ (2 * q) ^ (∅ : Finset X).card).trans
      (single_le_sum (f := fun T : Finset X => (2 * q) ^ T.card)
        (fun T _ => pow_nonneg (by linarith) _) hemp)
  · have hhalf : (1 / 2 : ℝ) < coverCost q G :=
      lt_of_not_ge fun hle => hnot ⟨G, hG, hle⟩
    have hdouble : 2 * coverCost q G ≤ coverCost (2 * q) G := by
      rw [coverCost, coverCost, mul_sum]
      refine sum_le_sum fun T hT => ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
      have hpos : 1 ≤ T.card := card_pos.mpr (ne_empty_iff_nonempty.mp fun h => hemp (h ▸ hT))
      exact le_self_pow₀ (by norm_num) (Nat.ne_of_gt hpos)
    linarith

/-- **The Kahn–Kalai conjecture (`C = 20`)** ([KahnKalai2007, Conjecture 1]; after
[ParkPham2024, Theorem 1.1]): for every `ℓ`-bounded family `H : Finset (Finset X)` and every
`0 ≤ q`, if `H` is not `q`-small (`¬ Probability.Spread.IsSmall q H`), then
`1 / 2 < productProb (min 1 (20 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`. -/
theorem kahnKalai_threshold_le {ℓ : ℕ} {H : Finset (Finset X)}
    (hHℓ : ∀ S ∈ H, S.card ≤ ℓ) {q : ℝ} (hq0 : 0 ≤ q)
    (hnot : ¬ IsSmall q (H : Set (Finset X))) :
    1 / 2 < productProb (min 1 (20 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) * q))
      (upperClosure H : Set (Finset X)) := by
  have hmain := coverCost_sub_le_productProb hHℓ (by linarith : 0 ≤ 2 * q)
    (fun _ hG => one_le_coverCost_two_mul_of_not_isSmall hq0 hnot hG)
  rw [show 10 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) * (2 * q) =
      20 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) * q by ring] at hmain
  linarith

omit [Fintype X] in
/-- Every cover of a fractionally `q`-spread family has `q`-cover cost at least `1`
([FrankstonKahnNarayananPark2021, §1]). -/
theorem one_le_coverCost_of_isFractionalSpread {q : ℝ} {H : Finset (Finset X)}
    (hsp : IsFractionalSpread q H) {G : Finset (Finset X)} (hG : IsCover G H) :
    1 ≤ coverCost q G := by
  obtain ⟨ν, hν0, hν1, hνsp⟩ := hsp
  have hsub : H ⊆ G.biUnion fun T => H.filter (T ⊆ ·) := by
    intro S hS
    obtain ⟨T, hTG, hTS⟩ := hG S hS
    exact Finset.mem_biUnion.mpr ⟨T, hTG, Finset.mem_filter.mpr ⟨hS, hTS⟩⟩
  have hbi :
      ∀ s : Finset (Finset X),
        ∑ S ∈ s.biUnion (fun T => H.filter (T ⊆ ·)), ν S ≤
          ∑ T ∈ s, ∑ S ∈ H.filter (T ⊆ ·), ν S := by
    intro s
    induction s using Finset.induction with
    | empty => simp only [biUnion_empty, sum_empty, le_refl]
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu := Finset.sum_union_inter (s₁ := H.filter (a ⊆ ·))
        (s₂ := s.biUnion fun T => H.filter (T ⊆ ·)) (f := ν)
      have hi : 0 ≤ ∑ S ∈ H.filter (a ⊆ ·) ∩ s.biUnion (fun T => H.filter (T ⊆ ·)), ν S :=
        Finset.sum_nonneg fun _ _ => hν0 _
      linarith
  calc (1 : ℝ) = ∑ S ∈ H, ν S := hν1.symm
    _ ≤ ∑ S ∈ G.biUnion fun T => H.filter (T ⊆ ·), ν S :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hν0 _
    _ ≤ ∑ T ∈ G, ∑ S ∈ H.filter (T ⊆ ·), ν S := hbi G
    _ ≤ ∑ T ∈ G, q ^ T.card := Finset.sum_le_sum fun T _ => hνsp T
    _ = coverCost q G := rfl

/-- **The Frankston–Kahn–Narayanan–Park `q`-spread threshold theorem (`C = 10`)**
(after [FrankstonKahnNarayananPark2021, Theorem 1.6] and [ParkPham2024, Theorem 1.1]): every
`ℓ`-bounded fractionally `q`-spread family `H : Finset (Finset X)` (`0 ≤ q`) satisfies
`29 / 50 ≤ productProb (min 1 (10 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`. -/
theorem spread_threshold_ge {ℓ : ℕ} {H : Finset (Finset X)} (hHℓ : ∀ S ∈ H, S.card ≤ ℓ)
    {q : ℝ} (hq0 : 0 ≤ q) (hsp : IsFractionalSpread q H) :
    29 / 50 ≤ productProb (min 1 (10 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) * q))
      (upperClosure H : Set (Finset X)) := by
  have hmain := coverCost_sub_le_productProb hHℓ hq0
    (fun G hG => one_le_coverCost_of_isFractionalSpread hsp hG)
  linarith

/-- **Iterated-layer `(α, (21 / 50) ^ ℓ)`-robust threshold bound (`C = 10`):** for any `ℓ : ℕ`,
`α ∈ (0, 1]`, and nonempty `w`-bounded family `H : Finset (Finset X)` that is
`(10 * ℓ * (Nat.log 2 w + 1) / α)`-spread, a `p`-biased random subset at density `α` contains a
member of `H` with probability at least `1 - (21 / 50) ^ ℓ` (after
[AlweissLovettWuZhang2021, Theorem 1.9] and [FrankstonKahnNarayananPark2021, Theorem 1.6] via
[ParkPham2024, Theorems 1.1–1.2] and `BitString.bernoulliAverage_lowerSet_pow_le`). -/
theorem productProb_upperClosure_ge_of_iterated_spread {w ℓ : ℕ}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {H : Finset (Finset X)} (hHne : H.Nonempty) (hHw : ∀ S ∈ H, S.card ≤ w)
    (hspread : Cslib.IsSpread (10 * (ℓ : ℝ) * ((Nat.log 2 w + 1 : ℕ) : ℝ) / α) H) :
    1 - (21 / 50 : ℝ) ^ ℓ ≤ productProb α (upperClosure H : Set (Finset X)) := by
  classical
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simpa only [pow_zero, sub_self] using
      productProb_nonneg hα0.le hα1 (upperClosure H : Set (Finset X))
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlog_pos : (0 : ℝ) < ((Nat.log 2 w + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  set κ : ℝ := 10 * (ℓ : ℝ) * ((Nat.log 2 w + 1 : ℕ) : ℝ) / α
  have hκ_pos : 0 < κ := by positivity
  have hfrac : IsFractionalSpread κ⁻¹ H :=
    isFractionalSpread_inv_of_isSpread hHne hκ_pos hspread
  set p₁ : ℝ := α / (ℓ : ℝ)
  have hp₁0 : 0 ≤ p₁ := by positivity
  have hp₁1 : p₁ ≤ 1 := (div_le_one hℓ_pos).mpr (hα1.trans hℓ_ge1)
  have hp_eq : 10 * ((Nat.log 2 w + 1 : ℕ) : ℝ) * κ⁻¹ = p₁ := by
    simp only [κ, p₁]
    field_simp [hℓ_pos.ne', hlog_pos.ne', hα0.ne']
  have hhit1 : (29 / 50 : ℝ) ≤ productProb p₁ (upperClosure H : Set (Finset X)) := by
    have hst := spread_threshold_ge hHw (inv_nonneg.mpr hκ_pos.le) hfrac
    rwa [hp_eq, min_eq_right hp₁1] at hst
  let miss : Set (X → Bool) := {x | (Finset.univ.filter fun i => x i = true) ∉ upperClosure H}
  have hmiss_lower : IsLowerSet miss := by
    intro x y hyx hx hmem
    refine hx (isUpperSet_upperClosure H ?_ hmem)
    intro i hi
    obtain ⟨_, hyi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Bool.le_iff_imp.mp (hyx i) hyi⟩
  have hmiss_eq (p : ℝ) :
      BitString.bernoulliAverage p (miss.indicator (1 : (X → Bool) → ℝ)) =
        1 - productProb p (upperClosure H : Set (Finset X)) := by
    have hpt (x : X → Bool) :
        miss.indicator (1 : (X → Bool) → ℝ) x =
          1 - (upperClosure H : Set (Finset X)).indicator 1
            (Finset.univ.filter fun i => x i = true) := by
      by_cases hx : (Finset.univ.filter fun i => x i = true) ∈ upperClosure H <;>
        simp [miss, hx]
    calc BitString.bernoulliAverage p (miss.indicator (1 : (X → Bool) → ℝ))
        = BitString.bernoulliAverage p (fun x =>
            1 - (upperClosure H : Set (Finset X)).indicator 1
              (Finset.univ.filter fun i => x i = true)) := congrArg _ (funext hpt)
      _ = 1 - productProb p (upperClosure H : Set (Finset X)) := by
            rw [BitString.bernoulliAverage_sub, BitString.bernoulliAverage_const]
            rfl
  have htrans := BitString.bernoulliAverage_lowerSet_pow_le hmiss_lower hp₁0 hp₁1 hα1 ℓ
    (le_of_eq (mul_div_cancel₀ α hℓ_pos.ne'))
  rw [hmiss_eq α, hmiss_eq p₁] at htrans
  have hmiss1_nn : 0 ≤ 1 - productProb p₁ (upperClosure H : Set (Finset X)) := by
    rw [← hmiss_eq p₁]
    exact (BitString.bernoulliAverage_indicator_mem_Icc miss hp₁0 hp₁1).1
  have hpow : (1 - productProb p₁ (upperClosure H : Set (Finset X))) ^ ℓ ≤ (21 / 50 : ℝ) ^ ℓ :=
    pow_le_pow_left₀ hmiss1_nn (by linarith) ℓ
  linarith

end RealThresholds

end Cslib.Threshold
