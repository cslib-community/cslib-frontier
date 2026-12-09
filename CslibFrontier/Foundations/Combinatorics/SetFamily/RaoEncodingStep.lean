/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-`Real` Inhomogeneous & Homogeneous `C = 4` Rao Coding-Fragmentation Bound (`hit ≥ 4 / 5`)

Pure-`ℚ`, zero-`Real`, zero-`noncomputable` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of the rational homogeneous and inhomogeneous `p`-biased product-measure API
(`Cslib.SetFamily.*`) and the sharpened `C = 4` Rao / Park–Pham coding-fragmentation probability
bound for random-set hitting of spread and fractionally spread families (after [Rao2020],
[AlweissLovettWuZhang2021], [FrankstonKahnNarayananPark2021], and [ParkPham2024]):

1. **Pure-`ℚ` homogeneous and inhomogeneous `p`-biased product laws & spreadness:**
   `upperClosure`, `ratBernWt`, `ratBernProb`, `ratProdWt`, `ratInhomBernProb`, `inhomOddsStep`,
   `binomTailErr`, `IsRatSpread`, `IsRatFracSpread`, `HasRatFracCoverLe`, total probability
   (`ratInhomBernProb_univ`, `ratBernProb_univ`), agreement on constant marginals
   (`ratInhomBernProb_const`), upper-event monotonicity (`ratBernProb_mono_p`), and
   `isRatFracSpread_of_isRatSpread`.
2. **Disjoint-event max-multiplicative inhomogeneous `C = 4` coding step:**
   For any coordinate weight profile `q : X → ℚ` (`0 ≤ q x`) and width-`≤ ℓ` set family `H`,
   splitting `2 ^ X` into `upperClosure H` and its complement under the exact odds-ratio density
   `inhomOddsStep q a x = q x / (q x + a)` collapses trajectory error accumulation to a trajectory
   maximum `max (1 + binomTailErr ℓ t a) K` (`inhom_coverCost_step_le`). Specializing `t = 0`
   yields the single-round inhomogeneous Paley–Zygmund cover bound `(1 + a) ^ ℓ`
   (`inhom_paleyZygmund_coverCost_le`), while iterating `t = ℓ / 2` at `a = 1 / 4` via Pascal
   symmetry (`binomTailErr ℓ (ℓ / 2) (1 / 4) ≤ 1 / 4`) yields the `5 / 4` (`hit ≥ 4 / 5`)
   multi-round inhomogeneous threshold bounds (`inhom_halving_coverCost_le`,
   `inhom_halving_coverCost_le_min`).
3. **Homogeneous `4 / 5 = 80%` specializations and `t`-round amplification:**
   Specializing to constant `q` via `ratInhomBernProb_const` immediately yields `rao_coverCost_le`,
   `rao_coverCost_le_min`, `rao_ratBernProb_ge_of_isRatFracSpread`,
   `rao_ratBernProb_ge_of_isRatSpread`, and `t`-round amplification `rao_spread_miss_prob_le`
   (`miss ≤ (1 / 5) ^ t` whenever `4 * t * (Nat.log 2 w + 1) ≤ α * κ`).

## Main definitions

* `Cslib.SetFamily.upperClosure`: upward closure of a finite set family on a finite ground type.
* `Cslib.SetFamily.ratBernWt`: exact `ℚ`-valued `p`-biased weight of a single subset `W ⊆ X`.
* `Cslib.SetFamily.ratBernProb`: exact `ℚ`-valued `p`-biased product probability on subsets of `X`.
* `Cslib.SetFamily.ratProdWt`: coordinate product weight `∏ x ∈ T, q x` over `ℚ`.
* `Cslib.SetFamily.ratInhomBernProb`: inhomogeneous `ℚ`-valued Bernoulli product probability on
  `2 ^ X`.
* `Cslib.SetFamily.inhomOddsStep`: exact per-round odds-ratio step `q x / (q x + a)`.
* `Cslib.SetFamily.binomTailErr`: binomial tail error `∑ r ∈ Icc (t + 1) ℓ, C(ℓ, r) a ^ r`.
* `Cslib.SetFamily.IsRatSpread`: division-free rational `κ`-spreadness.
* `Cslib.SetFamily.IsRatFracSpread`: fractional `q`-spreadness over `ℚ`.
* `Cslib.SetFamily.HasRatFracCoverLe`: rational fractional `q`-cover of bounded total weight.

## Main results

* `Cslib.SetFamily.ratInhomBernProb_univ`, `Cslib.SetFamily.ratInhomBernProb_const`,
  `Cslib.SetFamily.ratBernProb_univ`: total-probability identities and agreement on constant
  marginals.
* `Cslib.SetFamily.ratBernProb_mono_p`: monotonicity of `ratBernProb p U` in `p` for upper events.
* `Cslib.SetFamily.inhom_coverCost_step_le`: single-step max-multiplicative inhomogeneous
  cover-cost bound.
* `Cslib.SetFamily.inhom_paleyZygmund_coverCost_le`: `t = 0` single-round inhomogeneous `(1 + a)^ℓ`
  cover-cost bound.
* `Cslib.SetFamily.inhom_halving_coverCost_le`, `Cslib.SetFamily.inhom_halving_coverCost_le_min`:
  multi-round `C = 4` (`5 / 4` factor) inhomogeneous cover-cost bounds.
* `Cslib.SetFamily.rao_coverCost_le`: exact `C = 4` odds-ratio cover-cost threshold bound
  `c ≤ (5 / 4) * ratBernProb (1 - (1 / (1 + 4 * q)) ^ (Nat.log 2 w + 1)) (upperClosure H)`.
* `Cslib.SetFamily.rao_coverCost_le_min`: clamped `min 1 (4 * (Nat.log 2 w + 1) * q)` corollary.
* `Cslib.SetFamily.rao_ratBernProb_ge_of_isRatFracSpread`: single-pass `C = 4` fractional spread
  lemma (`hit ≥ 4 / 5`).
* `Cslib.SetFamily.rao_ratBernProb_ge_of_isRatSpread`: exact `1 - (κ / (κ + 4)) ^ (log₂ w + 1)`
  hitting bound (`hit ≥ 4 / 5`) for `κ`-spread families.
* `Cslib.SetFamily.rao_spread_miss_prob_le`: `t`-round iterated amplification bound
  `1 - ratBernProb α (upperClosure F) ≤ (1 / 5) ^ t`.

## References

* [A. Rao, *Coding for Sunflowers*][Rao2020]
* [R. Alweiss, S. Lovett, K. Wu, J. Zhang, *Improved bounds for the sunflower
  lemma*][AlweissLovettWuZhang2021]
* [K. Frankston, J. Kahn, B. Narayanan, J. Park, *Thresholds versus fractional
  expectation-thresholds*][FrankstonKahnNarayananPark2021]
* [J. Park, H. T. Pham, *A proof of the Kahn–Kalai conjecture*][ParkPham2024]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.SetFamily

open Finset

/-! ### 1. Pure-`ℚ` Homogeneous & Inhomogeneous `p`-Biased Product Laws, Spreadness, and Covers -/

/-- Upward closure `{W : Finset X | ∃ S ∈ H, S ⊆ W}` on a finite ground type `X`. -/
@[expose] def upperClosure {X : Type*} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) : Finset (Finset X) :=
  Finset.univ.filter fun W => ∃ S ∈ H, S ⊆ W

/-- Exact `ℚ`-valued `p`-biased Bernoulli weight of a single subset `W ⊆ X`. -/
@[expose] def ratBernWt {X : Type*} [Fintype X] (p : ℚ) (W : Finset X) : ℚ :=
  p ^ W.card * (1 - p) ^ (Fintype.card X - W.card)

/-- Exact `ℚ`-valued `p`-biased Bernoulli product probability of `U ⊆ 2 ^ X`. -/
@[expose] def ratBernProb {X : Type*} [Fintype X] (p : ℚ) (U : Finset (Finset X)) : ℚ :=
  ∑ W ∈ U, p ^ W.card * (1 - p) ^ (Fintype.card X - W.card)

/-- Coordinate product weight `∏ x ∈ T, q x` over `ℚ`. -/
@[expose] def ratProdWt {X : Type*} (q : X → ℚ) (T : Finset X) : ℚ :=
  ∏ x ∈ T, q x

private def ratInhomBernWt {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → ℚ) (W : Finset X) : ℚ :=
  (∏ x ∈ W, p x) * (∏ x ∈ Finset.univ \ W, (1 - p x))

/-- Inhomogeneous `ℚ`-valued Bernoulli product probability of an event `U ⊆ 2 ^ X`. -/
@[expose] def ratInhomBernProb {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → ℚ) (U : Finset (Finset X)) : ℚ :=
  ∑ W ∈ U, (∏ x ∈ W, p x) * (∏ x ∈ Finset.univ \ W, (1 - p x))

/-- Exact per-round odds-ratio coordinate density `q x / (q x + a)`. -/
@[expose] def inhomOddsStep {X : Type*} (q : X → ℚ) (a : ℚ) (x : X) : ℚ :=
  q x / (q x + a)

/-- Binomial tail error `∑ r ∈ Icc (t + 1) ℓ, C(ℓ, r) a ^ r` over `ℚ`. -/
@[expose] def binomTailErr (ℓ t : ℕ) (a : ℚ) : ℚ :=
  ∑ r ∈ Icc (t + 1) ℓ, (ℓ.choose r : ℚ) * a ^ r

/-- Division-free rational `κ`-spreadness (after [AlweissLovettWuZhang2021], Def. 1.10;
[Rao2020]). -/
@[expose] def IsRatSpread {X : Type*} [DecidableEq X] (κ : ℚ) (F : Finset (Finset X)) : Prop :=
  ∀ T : Finset X, κ ^ T.card * ((F.filter (T ⊆ ·)).card : ℚ) ≤ (F.card : ℚ)

/-- Fractional `q`-spreadness over `ℚ` ([FrankstonKahnNarayananPark2021], Section 1). -/
@[expose] def IsRatFracSpread {X : Type*} [DecidableEq X] (q : ℚ)
    (H : Finset (Finset X)) : Prop :=
  ∃ ν : Finset X → ℚ, (∀ S ∈ H, 0 ≤ ν S) ∧ (∑ S ∈ H, ν S = 1) ∧
    ∀ T : Finset X, (∑ S ∈ H with T ⊆ S, ν S) ≤ q ^ T.card

/-- Rational fractional `q`-cover of `H` of total weight at most `c` ([Talagrand2010Small]). -/
@[expose] def HasRatFracCoverLe {X : Type*} [Fintype X] (q c : ℚ)
    (H : Finset (Finset X)) : Prop :=
  ∃ g : Finset X → ℚ, (∀ T, 0 ≤ g T) ∧ (∀ S ∈ H, 1 ≤ ∑ T ∈ S.powerset, g T) ∧
    (∑ T : Finset X, g T * q ^ T.card) ≤ c

private theorem ratProdWt_nonneg {X : Type*} {q : X → ℚ} (hq : ∀ x, 0 ≤ q x) (T : Finset X) :
    0 ≤ ratProdWt q T :=
  prod_nonneg fun x _ => hq x

private theorem ratBernWt_nonneg {X : Type*} [Fintype X] {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W : Finset X) : 0 ≤ ratBernWt p W :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.2 hp1) _)

private theorem ratInhomBernWt_nonneg {X : Type*} [Fintype X] [DecidableEq X] {p : X → ℚ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (W : Finset X) :
    0 ≤ ratInhomBernWt p W :=
  mul_nonneg (prod_nonneg fun x _ => hp0 x) (prod_nonneg fun x _ => sub_nonneg.2 (hp1 x))

private theorem ratInhomBernWt_const {X : Type*} [Fintype X] [DecidableEq X] (p : ℚ)
    (W : Finset X) : ratInhomBernWt (fun _ => p) W = ratBernWt p W := by
  simp only [ratInhomBernWt, ratBernWt, prod_const, card_sdiff_of_subset (subset_univ W), card_univ]

private theorem sum_powerset_prod_mul_prod {X : Type*} [DecidableEq X] (S : Finset X)
    (a b : X → ℚ) :
    ∑ A ∈ S.powerset, (∏ x ∈ A, a x) * (∏ x ∈ S \ A, b x) = ∏ x ∈ S, (a x + b x) := by
  induction S using Finset.induction_on with
  | empty => simp only [powerset_empty, sum_singleton, prod_empty, sdiff_empty, mul_one]
  | @insert x s hx ih =>
    rw [powerset_insert, sum_union]
    · rw [sum_image]
      · have h1 : ∑ A ∈ s.powerset, (∏ y ∈ A, a y) * (∏ y ∈ insert x s \ A, b y) =
            b x * ∑ A ∈ s.powerset, (∏ y ∈ A, a y) * (∏ y ∈ s \ A, b y) := by
          rw [mul_sum]
          refine sum_congr rfl fun A hA => ?_
          have hxA : x ∉ A := fun h => hx (mem_powerset.1 hA h)
          rw [insert_sdiff_of_notMem s hxA, prod_insert (fun h => hx (sdiff_subset h))]
          ring
        have h2 : ∑ A ∈ s.powerset,
              (∏ y ∈ insert x A, a y) * (∏ y ∈ insert x s \ insert x A, b y) =
            a x * ∑ A ∈ s.powerset, (∏ y ∈ A, a y) * (∏ y ∈ s \ A, b y) := by
          rw [mul_sum]
          refine sum_congr rfl fun A hA => ?_
          have hxA : x ∉ A := fun h => hx (mem_powerset.1 hA h)
          have hsdiff : insert x s \ insert x A = s \ A := by
            ext y; simp only [mem_sdiff, mem_insert]
            have hyx : y = x → y ∉ s := fun h => h ▸ hx
            tauto
          rw [prod_insert hxA, hsdiff]
          ring
        rw [h1, h2, ih, prod_insert hx]
        ring
      · intro A hA B hB hAB
        have hxA : x ∉ A := fun h => hx (mem_powerset.1 hA h)
        have hxB : x ∉ B := fun h => hx (mem_powerset.1 hB h)
        simpa only [erase_insert hxA, erase_insert hxB] using congrArg (·.erase x) hAB
    · refine disjoint_left.2 fun A hA hAim => ?_
      obtain ⟨B, -, rfl⟩ := mem_image.1 hAim
      exact hx (mem_powerset.1 hA (mem_insert_self x B))

/-- Binomial expansion over `S.powerset` in `ℚ`. -/
theorem sum_powerset_pow_mul_pow {X : Type*} (S : Finset X) (a b : ℚ) :
    ∑ A ∈ S.powerset, a ^ A.card * b ^ (S.card - A.card) = (a + b) ^ S.card := by
  classical
  have h := sum_powerset_prod_mul_prod S (fun _ => a) (fun _ => b)
  rw [prod_const] at h
  rw [← h]
  refine sum_congr rfl fun A hA => ?_
  rw [prod_const, prod_const, card_sdiff_of_subset (mem_powerset.1 hA)]

/-- The inhomogeneous Bernoulli weights sum to `1` over `2 ^ X`. -/
theorem ratInhomBernProb_univ {X : Type*} [Fintype X] [DecidableEq X] (p : X → ℚ) :
    ratInhomBernProb p (Finset.univ : Finset (Finset X)) = 1 := by
  have huniv : (Finset.univ : Finset (Finset X)) = (Finset.univ : Finset X).powerset := by
    ext W
    simp only [mem_univ, mem_powerset, subset_univ]
  rw [ratInhomBernProb, huniv]
  simpa only [add_sub_cancel, prod_const_one] using
    sum_powerset_prod_mul_prod (Finset.univ : Finset X) p (fun x => 1 - p x)

/-- Constant inhomogeneous marginals agree with homogeneous `ratBernProb`. -/
theorem ratInhomBernProb_const {X : Type*} [Fintype X] [DecidableEq X] (p : ℚ)
    (U : Finset (Finset X)) :
    ratInhomBernProb (fun _ => p) U = ratBernProb p U :=
  sum_congr rfl fun W _ => ratInhomBernWt_const p W

/-- Total-probability identity for `ratBernProb`: the sum of weights over all subsets is `1`. -/
theorem ratBernProb_univ {X : Type*} [Fintype X] (p : ℚ) :
    ratBernProb p (Finset.univ : Finset (Finset X)) = 1 := by
  classical
  rw [← ratInhomBernProb_const, ratInhomBernProb_univ]

private theorem ratBernProb_mono_set {X : Type*} [Fintype X] {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {U V : Finset (Finset X)} (hUV : U ⊆ V) : ratBernProb p U ≤ ratBernProb p V :=
  sum_le_sum_of_subset_of_nonneg hUV fun W _ _ => ratBernWt_nonneg hp0 hp1 W

/-- Every event has `ratBernProb` at most `1` for `p ∈ [0, 1]`. -/
theorem ratBernProb_le_one {X : Type*} [Fintype X] {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Finset (Finset X)) : ratBernProb p U ≤ 1 :=
  (ratBernProb_mono_set hp0 hp1 (subset_univ U)).trans_eq (ratBernProb_univ p)

private theorem ratInhomBernWt_inner_sum {X : Type*} [Fintype X] [DecidableEq X]
    (p₂ : X → ℚ) {W W₁ : Finset X} (hW₁sub : W₁ ⊆ W) :
    ∑ D ∈ W₁.powerset, ratInhomBernWt p₂ ((W \ W₁) ∪ D) =
      (∏ x ∈ W \ W₁, p₂ x) * (∏ x ∈ Finset.univ \ W, (1 - p₂ x)) := by
  have hpull : ∑ D ∈ W₁.powerset, ratInhomBernWt p₂ ((W \ W₁) ∪ D) =
      (∏ x ∈ W \ W₁, p₂ x) * (∏ x ∈ Finset.univ \ W, (1 - p₂ x)) *
        ∑ D ∈ W₁.powerset, (∏ x ∈ D, p₂ x) * (∏ x ∈ W₁ \ D, (1 - p₂ x)) := by
    rw [mul_sum]
    refine sum_congr rfl fun D hD => ?_
    have hDsub : D ⊆ W₁ := mem_powerset.1 hD
    have hdisj1 : Disjoint (W \ W₁) D := disjoint_sdiff_self_left.mono_right hDsub
    have hrem_eq : Finset.univ \ ((W \ W₁) ∪ D) = (Finset.univ \ W) ∪ (W₁ \ D) := by
      ext x; simp only [mem_sdiff, mem_univ, true_and, mem_union]
      have h1 := @hW₁sub x; have h2 := @hDsub x; tauto
    have hdisj2 : Disjoint (Finset.univ \ W) (W₁ \ D) :=
      disjoint_left.2 fun x hx1 hx2 => (mem_sdiff.1 hx1).right (hW₁sub (mem_sdiff.1 hx2).left)
    rw [ratInhomBernWt, prod_union hdisj1, hrem_eq, prod_union hdisj2]
    ring
  rw [hpull, sum_powerset_prod_mul_prod,
    show (∏ x ∈ W₁, (p₂ x + (1 - p₂ x))) = 1 by simp only [add_sub_cancel, prod_const_one],
    mul_one]

private theorem ratInhomBernWt_union_fiber {X : Type*} [Fintype X] [DecidableEq X]
    (p₁ p₂ : X → ℚ) (W : Finset X) :
    ∑ W₁ ∈ W.powerset, ratInhomBernWt p₁ W₁ *
      ∑ D ∈ W₁.powerset, ratInhomBernWt p₂ ((W \ W₁) ∪ D) =
    ratInhomBernWt (fun x => p₁ x + p₂ x - p₁ x * p₂ x) W := by
  have houter :
      ∑ W₁ ∈ W.powerset, ratInhomBernWt p₁ W₁ *
        ((∏ x ∈ W \ W₁, p₂ x) * (∏ x ∈ Finset.univ \ W, (1 - p₂ x))) =
      (∏ x ∈ Finset.univ \ W, ((1 - p₁ x) * (1 - p₂ x))) *
        ∑ W₁ ∈ W.powerset, (∏ x ∈ W₁, p₁ x) * (∏ x ∈ W \ W₁, (1 - p₁ x) * p₂ x) := by
    rw [mul_sum]
    refine sum_congr rfl fun W₁ hW₁ => ?_
    have hW₁sub : W₁ ⊆ W := mem_powerset.1 hW₁
    have hrem : Finset.univ \ W₁ = (Finset.univ \ W) ∪ (W \ W₁) := by
      ext x; simp only [mem_sdiff, mem_univ, true_and, mem_union]
      have h1 := @hW₁sub x; tauto
    have hdisj : Disjoint (Finset.univ \ W) (W \ W₁) :=
      disjoint_left.2 fun x hx1 hx2 => (mem_sdiff.1 hx1).right (mem_sdiff.1 hx2).left
    rw [ratInhomBernWt, hrem, prod_union hdisj, prod_mul_distrib, prod_mul_distrib]
    ring
  calc
    ∑ W₁ ∈ W.powerset, ratInhomBernWt p₁ W₁ *
        ∑ D ∈ W₁.powerset, ratInhomBernWt p₂ ((W \ W₁) ∪ D)
      = ∑ W₁ ∈ W.powerset, ratInhomBernWt p₁ W₁ *
          ((∏ x ∈ W \ W₁, p₂ x) * (∏ x ∈ Finset.univ \ W, (1 - p₂ x))) :=
        sum_congr rfl fun W₁ hW₁ => by rw [ratInhomBernWt_inner_sum p₂ (mem_powerset.1 hW₁)]
    _ = (∏ x ∈ Finset.univ \ W, ((1 - p₁ x) * (1 - p₂ x))) *
          (∏ x ∈ W, (p₁ x + (1 - p₁ x) * p₂ x)) := by
        rw [houter, sum_powerset_prod_mul_prod]
    _ = ratInhomBernWt (fun x => p₁ x + p₂ x - p₁ x * p₂ x) W := by
        unfold ratInhomBernWt; rw [mul_comm]
        congr 1
        · exact prod_congr rfl fun _ _ => by ring
        · exact prod_congr rfl fun _ _ => by ring

private theorem sum_union_fiber_eq_sum_powerset {X : Type*} [Fintype X] [DecidableEq X]
    (a b : Finset X → ℚ) (W : Finset X) :
    ∑ p ∈ (Finset.univ : Finset (Finset X × Finset X)).filter (fun p => p.fst ∪ p.snd = W),
        a p.fst * b p.snd =
      ∑ W₁ ∈ W.powerset, a W₁ * ∑ D ∈ W₁.powerset, b ((W \ W₁) ∪ D) := by
  have hsigma : ∑ W₁ ∈ W.powerset, a W₁ * ∑ D ∈ W₁.powerset, b ((W \ W₁) ∪ D) =
      ∑ x ∈ W.powerset.sigma (fun W₁ => W₁.powerset), a x.fst * b ((W \ x.fst) ∪ x.snd) := by
    rw [sum_sigma]
    exact sum_congr rfl fun W₁ _ => by rw [mul_sum]
  rw [hsigma]
  refine sum_bij (fun p _ => ⟨p.fst, p.fst ∩ p.snd⟩) ?_ ?_ ?_ ?_
  · intro p hp
    have hU : p.fst ∪ p.snd = W := (mem_filter.1 hp).right
    exact mem_sigma.2 ⟨mem_powerset.2 (hU ▸ subset_union_left), mem_powerset.2 inter_subset_left⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hU₁ : p₁.fst ∪ p₁.snd = W := (mem_filter.1 hp₁).right
    have hU₂ : p₂.fst ∪ p₂.snd = W := (mem_filter.1 hp₂).right
    have hfst : p₁.fst = p₂.fst := congrArg Sigma.fst heq
    have hsnd : p₁.fst ∩ p₁.snd = p₂.fst ∩ p₂.snd := by
      simpa only [Sigma.mk.inj_iff, hfst, heq_eq_eq, true_and] using heq
    refine Prod.ext hfst (Finset.ext fun x => ?_)
    have hx1 : x ∈ p₁.snd ↔ x ∈ p₁.fst ∩ p₁.snd ∨ x ∈ W \ p₁.fst := by
      rw [← hU₁, mem_inter, mem_sdiff, mem_union]; tauto
    have hx2 : x ∈ p₂.snd ↔ x ∈ p₂.fst ∩ p₂.snd ∨ x ∈ W \ p₂.fst := by
      rw [← hU₂, mem_inter, mem_sdiff, mem_union]; tauto
    rw [hx1, hx2, hsnd, hfst]
  · intro x hx
    obtain ⟨h1', h2'⟩ := mem_sigma.1 hx
    have hW₁ : x.fst ⊆ W := mem_powerset.1 h1'
    have hD : x.snd ⊆ x.fst := mem_powerset.1 h2'
    refine ⟨(x.fst, (W \ x.fst) ∪ x.snd), mem_filter.2 ⟨mem_univ _, ?_⟩,
      Sigma.ext rfl (heq_of_eq ?_)⟩
    · ext y
      simp only [mem_union, mem_sdiff]
      exact ⟨by rintro (hy | ⟨hy, _⟩ | hy); exacts [hW₁ hy, hy, hW₁ (hD hy)],
        fun hy => by by_cases hy1 : y ∈ x.fst; exacts [Or.inl hy1, Or.inr (Or.inl ⟨hy, hy1⟩)]⟩
    · ext y
      simp only [mem_inter, mem_union, mem_sdiff]
      exact ⟨by rintro ⟨hy1, ⟨_, hny1⟩ | hy2⟩; exacts [absurd hy1 hny1, hy2],
        fun hy2 => ⟨hD hy2, Or.inr hy2⟩⟩
  · intro p hp
    have hU : p.fst ∪ p.snd = W := (mem_filter.1 hp).right
    have hrec : (W \ p.fst) ∪ (p.fst ∩ p.snd) = p.snd := by
      ext x; rw [← hU]; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    rw [hrec]

private theorem sum_ratInhomBernWt_union {X : Type*} [Fintype X] [DecidableEq X]
    (p₁ p₂ : X → ℚ) (f : Finset X → ℚ) :
    ∑ W₁ : Finset X, ratInhomBernWt p₁ W₁ * ∑ W₂ : Finset X, ratInhomBernWt p₂ W₂ * f (W₁ ∪ W₂) =
      ∑ W : Finset X, ratInhomBernWt (fun x => p₁ x + p₂ x - p₁ x * p₂ x) W * f W := by
  have h1 : ∑ W₁ : Finset X, ratInhomBernWt p₁ W₁ *
        ∑ W₂ : Finset X, ratInhomBernWt p₂ W₂ * f (W₁ ∪ W₂) =
      ∑ q : Finset X × Finset X, ratInhomBernWt p₁ q.fst * ratInhomBernWt p₂ q.snd *
        f (q.fst ∪ q.snd) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun W₁ _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [h1, ← sum_fiberwise_of_maps_to (g := fun q : Finset X × Finset X => q.fst ∪ q.snd)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun W _ => ?_
  have hconst : ∑ q ∈ (Finset.univ : Finset (Finset X × Finset X)).filter
        (fun q => q.fst ∪ q.snd = W),
        ratInhomBernWt p₁ q.fst * ratInhomBernWt p₂ q.snd * f (q.fst ∪ q.snd) =
      (∑ q ∈ (Finset.univ : Finset (Finset X × Finset X)).filter (fun q => q.fst ∪ q.snd = W),
        ratInhomBernWt p₁ q.fst * ratInhomBernWt p₂ q.snd) * f W := by
    rw [sum_mul]; exact sum_congr rfl fun q hq => by rw [(mem_filter.1 hq).right]
  rw [hconst, sum_union_fiber_eq_sum_powerset, ratInhomBernWt_union_fiber]

private theorem sum_ratBernWt_union {X : Type*} [Fintype X] [DecidableEq X] (p₁ p₂ : ℚ)
    (f : Finset X → ℚ) :
    ∑ W₁ : Finset X, ratBernWt p₁ W₁ * ∑ W₂ : Finset X, ratBernWt p₂ W₂ * f (W₁ ∪ W₂) =
      ∑ W : Finset X, ratBernWt (p₁ + p₂ - p₁ * p₂) W * f W := by
  simpa only [ratInhomBernWt_const] using
    sum_ratInhomBernWt_union (fun _ : X => p₁) (fun _ : X => p₂) f

private theorem ratInhomBernProb_mono_p {X : Type*} [Fintype X] [DecidableEq X]
    {U : Finset (Finset X)} (hup : ∀ W₁ W₂, W₁ ∈ U → W₁ ⊆ W₂ → W₂ ∈ U)
    {p₁ p₂ : X → ℚ} (hp₁0 : ∀ x, 0 ≤ p₁ x) (hp₁₂ : ∀ x, p₁ x ≤ p₂ x)
    (hp₂1 : ∀ x, p₂ x ≤ 1) :
    ratInhomBernProb p₁ U ≤ ratInhomBernProb p₂ U := by
  let r : X → ℚ := fun x => if p₁ x = 1 then 0 else (p₂ x - p₁ x) / (1 - p₁ x)
  have hr0 : ∀ x, 0 ≤ r x := fun x => by
    dsimp only [r]; split_ifs with hx
    · exact le_rfl
    · exact div_nonneg (sub_nonneg.2 (hp₁₂ x)) (sub_nonneg.2 ((hp₁₂ x).trans (hp₂1 x)))
  have hr1 : ∀ x, r x ≤ 1 := fun x => by
    dsimp only [r]; split_ifs with hx
    · exact zero_le_one
    · have hpos : 0 < 1 - p₁ x := sub_pos.2 (lt_of_le_of_ne ((hp₁₂ x).trans (hp₂1 x)) hx)
      exact (div_le_one hpos).2 (by linarith [hp₂1 x])
  have hcomb : (fun x => p₁ x + r x - p₁ x * r x) = p₂ := by
    funext x; dsimp only [r]; split_ifs with hx
    · have hp2 : p₂ x = 1 := le_antisymm (hp₂1 x) (hx ▸ hp₁₂ x)
      rw [hx, hp2]; ring
    · have hne : 1 - p₁ x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
      field_simp [hne]; ring
  have hind : ∀ p, ratInhomBernProb p U =
      ∑ W : Finset X, ratInhomBernWt p W * if W ∈ U then (1 : ℚ) else 0 := fun p => by
    simp only [ratInhomBernProb, ratInhomBernWt, mul_ite, mul_one, mul_zero, sum_ite_mem,
      univ_inter]
  rw [hind p₁, hind p₂, ← hcomb,
    ← sum_ratInhomBernWt_union p₁ r (fun W => if W ∈ U then 1 else 0)]
  refine sum_le_sum fun W₁ _ => mul_le_mul_of_nonneg_left ?_
    (ratInhomBernWt_nonneg hp₁0 (fun x => (hp₁₂ x).trans (hp₂1 x)) W₁)
  split_ifs with hW₁
  · have hall : ∀ W₂ : Finset X, (if W₁ ∪ W₂ ∈ U then (1 : ℚ) else 0) = 1 := fun W₂ => by
      simp only [hup W₁ (W₁ ∪ W₂) hW₁ subset_union_left, ↓reduceIte]
    simp only [hall, mul_one]
    exact (ratInhomBernProb_univ r).ge
  · refine sum_nonneg fun W₂ _ => mul_nonneg (ratInhomBernWt_nonneg hr0 hr1 W₂) ?_
    split_ifs <;> norm_num

/-- Monotonicity of `ratBernProb p U` in `p ∈ [0, 1]` for any upward-closed event `U`. -/
theorem ratBernProb_mono_p {X : Type*} [Fintype X]
    {U : Finset (Finset X)} (hup : ∀ W₁ W₂, W₁ ∈ U → W₁ ⊆ W₂ → W₂ ∈ U)
    {p₁ p₂ : ℚ} (hp₁0 : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    ratBernProb p₁ U ≤ ratBernProb p₂ U := by
  classical
  rw [← ratInhomBernProb_const, ← ratInhomBernProb_const]
  exact ratInhomBernProb_mono_p hup (fun _ => hp₁0) (fun _ => hp₁₂) (fun _ => hp₂1)

/-- `upperClosure H` is upward-closed under subset inclusion. -/
theorem upperClosure_upper {X : Type*} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) :
    ∀ W₁ W₂, W₁ ∈ upperClosure H → W₁ ⊆ W₂ → W₂ ∈ upperClosure H := by
  intro W₁ W₂ hW₁ hsub
  obtain ⟨S, hS, hSW₁⟩ := (mem_filter.1 hW₁).right
  exact mem_filter.2 ⟨mem_univ _, S, hS, hSW₁.trans hsub⟩

private theorem one_sub_pow_le_mul {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ t : ℕ, 1 - (1 - p) ^ t ≤ (t : ℚ) * p
  | 0 => by simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul, le_refl]
  | t + 1 => by
    have ih := one_sub_pow_le_mul hp0 hp1 t
    have hstep : 1 - (1 - p) ^ (t + 1) = (1 - (1 - p) ^ t) + p * (1 - p) ^ t := by
      rw [pow_succ]; ring
    have hle1 : (1 - p) ^ t ≤ 1 := pow_le_one₀ (sub_nonneg.2 hp1) (by linarith)
    rw [hstep, Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem ratBernProb_union_miss_le {X : Type*} [Fintype X]
    {U : Finset (Finset X)} (hup : ∀ W₁ W₂, W₁ ∈ U → W₁ ⊆ W₂ → W₂ ∈ U)
    {p q : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    1 - ratBernProb (p + q - p * q) U ≤ (1 - ratBernProb p U) * (1 - ratBernProb q U) := by
  classical
  have hmiss : ∀ r : ℚ, 1 - ratBernProb r U =
      ∑ W : Finset X, ratBernWt r W * if W ∉ U then (1 : ℚ) else 0 := fun r => by
    have htot := ratBernProb_univ (X := X) r
    have hsplit : ratBernProb r (Finset.univ : Finset (Finset X)) =
        ratBernProb r U + ∑ W : Finset X, ratBernWt r W * if W ∉ U then (1 : ℚ) else 0 := by
      simp only [ratBernProb, ratBernWt, mul_ite, mul_one, mul_zero]
      rw [← sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset X)) (· ∈ U)]
      congr 1
      · rw [filter_mem_eq_inter, univ_inter]
      · rw [sum_filter]
    linarith
  rw [hmiss (p + q - p * q),
    ← sum_ratBernWt_union p q (fun W => if W ∉ U then (1 : ℚ) else 0),
    hmiss p, hmiss q, sum_mul]
  refine sum_le_sum fun W₁ _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (ratBernWt_nonneg hp0 hp1 W₁)
  rw [mul_sum]
  refine sum_le_sum fun W₂ _ => ?_
  have hw₂ := ratBernWt_nonneg hq0 hq1 W₂
  by_cases h1 : W₁ ∈ U
  · have h12 : W₁ ∪ W₂ ∈ U := hup W₁ (W₁ ∪ W₂) h1 subset_union_left
    simp only [h1, h12, not_true_eq_false, ↓reduceIte, mul_zero, zero_mul, le_refl]
  · by_cases h2 : W₂ ∈ U
    · have h12 : W₁ ∪ W₂ ∈ U := hup W₂ (W₁ ∪ W₂) h2 subset_union_right
      simp only [h1, h2, h12, not_true_eq_false, not_false_eq_true, ↓reduceIte, mul_zero, le_refl]
    · simp only [h1, h2, not_false_eq_true, ↓reduceIte, one_mul, mul_one]
      split_ifs
      · rw [mul_zero]; exact hw₂
      · rw [mul_one]

private theorem ratBernProb_iter_miss_le {X : Type*} [Fintype X]
    {U : Finset (Finset X)} (hup : ∀ W₁ W₂, W₁ ∈ U → W₁ ⊆ W₂ → W₂ ∈ U)
    {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ t : ℕ, 1 - ratBernProb (1 - (1 - p) ^ t) U ≤ (1 - ratBernProb p U) ^ t
  | 0 => by
    have h0 : 0 ≤ ratBernProb 0 U := sum_nonneg fun W _ => ratBernWt_nonneg le_rfl zero_le_one W
    simp only [pow_zero, sub_self]
    linarith
  | t + 1 => by
    have ih := ratBernProb_iter_miss_le hup hp0 hp1 t
    set pt : ℚ := 1 - (1 - p) ^ t
    have hpt0 : 0 ≤ pt := sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hp1) (by linarith))
    have hpt1 : pt ≤ 1 := sub_le_self 1 (pow_nonneg (sub_nonneg.2 hp1) t)
    have hcomb : p + pt - p * pt = 1 - (1 - p) ^ (t + 1) := by
      simp only [pt, pow_succ']; ring
    have hstep := hcomb ▸ ratBernProb_union_miss_le hup hp0 hp1 hpt0 hpt1
    have h1mp : 0 ≤ 1 - ratBernProb p U := sub_nonneg.2 (ratBernProb_le_one hp0 hp1 U)
    calc
      1 - ratBernProb (1 - (1 - p) ^ (t + 1)) U
        ≤ (1 - ratBernProb p U) * (1 - ratBernProb pt U) := hstep
      _ ≤ (1 - ratBernProb p U) * (1 - ratBernProb p U) ^ t :=
          mul_le_mul_of_nonneg_left ih h1mp
      _ = (1 - ratBernProb p U) ^ (t + 1) := by rw [pow_succ']

/-- Any nonempty `κ`-spread family (`0 < κ`) is fractionally `κ⁻¹`-spread via the uniform
distribution on `F`. -/
theorem isRatFracSpread_of_isRatSpread {X : Type*} [DecidableEq X]
    {κ : ℚ} {F : Finset (Finset X)} (hne : F.Nonempty) (hκ : 0 < κ) (hsp : IsRatSpread κ F) :
    IsRatFracSpread κ⁻¹ F := by
  have hFpos : (0 : ℚ) < (F.card : ℚ) := Nat.cast_pos.2 hne.card_pos
  refine ⟨fun _ => (F.card : ℚ)⁻¹, fun _ _ => inv_nonneg.2 hFpos.le, ?_, fun T => ?_⟩
  · rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hFpos.ne']
  · rw [sum_const, nsmul_eq_mul]
    have hT := hsp T
    have hpow : (0 : ℚ) < κ ^ T.card := pow_pos hκ T.card
    rw [inv_pow]
    calc
      ((F.filter (T ⊆ ·)).card : ℚ) * (F.card : ℚ)⁻¹
        = (κ ^ T.card * ((F.filter (T ⊆ ·)).card : ℚ)) * (κ ^ T.card * (F.card : ℚ))⁻¹ := by
          field_simp [hpow.ne', hFpos.ne']
      _ ≤ (F.card : ℚ) * (κ ^ T.card * (F.card : ℚ))⁻¹ :=
          mul_le_mul_of_nonneg_right hT (inv_nonneg.2 (mul_pos hpow hFpos).le)
      _ = (κ ^ T.card)⁻¹ := by field_simp [hpow.ne', hFpos.ne']

/-! ### 2. Disjoint-Event Max-Multiplicative Inhomogeneous Rao / Park–Pham Cover-Cost Engine -/

private def raoRounds : ℕ → ℕ
  | 0 => 0
  | ℓ + 1 => Nat.log 2 (ℓ + 1) + 1

private theorem raoRounds_succ : ∀ w : ℕ, raoRounds (w + 1) = raoRounds ((w + 1) / 2) + 1
  | 0 => by simp only [raoRounds, zero_add, Nat.log_one_right, show (1 : ℕ) / 2 = 0 by omega]
  | w + 1 => by
    have hpos : 0 < (w + 2) / 2 := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hlog : Nat.log 2 (w + 2) = Nat.log 2 ((w + 2) / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by omega) (by omega)
    rw [raoRounds, hlog, hm, raoRounds]

private theorem raoRounds_le_log_succ : ∀ w : ℕ, raoRounds w ≤ Nat.log 2 w + 1
  | 0 => by simp only [raoRounds, Nat.zero_le]
  | _ + 1 => le_rfl

private theorem two_mul_sum_Icc_choose_le (ℓ : ℕ) :
    2 * ∑ r ∈ Icc (ℓ / 2 + 1) ℓ, ℓ.choose r ≤ 2 ^ ℓ := by
  set m : ℕ := ℓ / 2 + 1
  have hdisj : Disjoint (Icc m ℓ) ((Icc m ℓ).image fun r => ℓ - r) := by
    refine disjoint_left.2 fun x hx hxIm => ?_
    obtain ⟨r, hr, hrx⟩ := mem_image.1 hxIm
    have hxm : m ≤ x := (mem_Icc.1 hx).left
    have hrm : m ≤ r := (mem_Icc.1 hr).left
    change ℓ - r = x at hrx
    omega
  have hinj : Set.InjOn (fun r => ℓ - r) (Icc m ℓ) := by
    intro r₁ hr₁ r₂ hr₂ h
    have hr₁le : r₁ ≤ ℓ := (mem_Icc.1 hr₁).right
    have hr₂le : r₂ ≤ ℓ := (mem_Icc.1 hr₂).right
    change ℓ - r₁ = ℓ - r₂ at h
    omega
  have himSum : ∑ r ∈ (Icc m ℓ).image (fun r => ℓ - r), ℓ.choose r =
      ∑ r ∈ Icc m ℓ, ℓ.choose r := by
    rw [sum_image hinj]
    exact sum_congr rfl fun r hr => Nat.choose_symm (mem_Icc.1 hr).right
  have hsub : Icc m ℓ ∪ (Icc m ℓ).image (fun r => ℓ - r) ⊆ range (ℓ + 1) := by
    intro x hx
    rw [mem_range]
    rcases mem_union.1 hx with hx | hxIm
    · exact Nat.lt_succ_of_le (mem_Icc.1 hx).right
    · obtain ⟨r, _, hrx⟩ := mem_image.1 hxIm
      change ℓ - r = x at hrx
      omega
  calc
    2 * ∑ r ∈ Icc m ℓ, ℓ.choose r
      = (∑ r ∈ Icc m ℓ, ℓ.choose r) +
          (∑ r ∈ (Icc m ℓ).image (fun r => ℓ - r), ℓ.choose r) := by rw [himSum, two_mul]
    _ = ∑ r ∈ Icc m ℓ ∪ (Icc m ℓ).image (fun r => ℓ - r), ℓ.choose r := (sum_union hdisj).symm
    _ ≤ ∑ r ∈ range (ℓ + 1), ℓ.choose r := sum_le_sum_of_subset hsub
    _ = 2 ^ ℓ := Nat.sum_range_choose ℓ

/-- Uniform Pascal-symmetry bound: `binomTailErr ℓ (ℓ / 2) (1 / 4) ≤ 1 / 4` for every `ℓ : ℕ`. -/
private theorem binomTailErr_halving_quarter_le (ℓ : ℕ) :
    binomTailErr ℓ (ℓ / 2) (1 / 4 : ℚ) ≤ 1 / 4 := by
  rcases ℓ with _ | ℓ'
  · rw [binomTailErr, show Icc (0 / 2 + 1) 0 = ∅ by decide, sum_empty]
    norm_num
  · set ℓ : ℕ := ℓ' + 1
    set m : ℕ := ℓ / 2 + 1
    have h2sum : 2 * ∑ r ∈ Icc m ℓ, ℓ.choose r ≤ 2 ^ ℓ := two_mul_sum_Icc_choose_le ℓ
    have hpow2 : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]
    have hsum_le : ∑ r ∈ Icc m ℓ, (ℓ.choose r : ℚ) ≤ (2 : ℚ) ^ (ℓ - 1) := by
      have hnat : ∑ r ∈ Icc m ℓ, ℓ.choose r ≤ 2 ^ (ℓ - 1) := by omega
      exact_mod_cast hnat
    have hexp_le : ℓ - 1 ≤ 2 * (m - 1) := by omega
    have hm_eq : m = (m - 1) + 1 := by omega
    have hpow4_lhs : (2 : ℚ) ^ (2 * (m - 1)) = (4 : ℚ) ^ (m - 1) := by
      rw [pow_mul]; norm_num
    have hpow4_rhs : (1 / 4 : ℚ) ^ m = (1 / 4 : ℚ) ^ (m - 1) * (1 / 4 : ℚ) := by
      conv_lhs => rw [hm_eq, pow_succ]
    calc
      binomTailErr ℓ (ℓ / 2) (1 / 4 : ℚ)
        = ∑ r ∈ Icc m ℓ, (ℓ.choose r : ℚ) * (1 / 4 : ℚ) ^ r := rfl
      _ ≤ ∑ r ∈ Icc m ℓ, (ℓ.choose r : ℚ) * (1 / 4 : ℚ) ^ m :=
          sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_Icc.1 hr).left)
            (Nat.cast_nonneg _)
      _ = (∑ r ∈ Icc m ℓ, (ℓ.choose r : ℚ)) * (1 / 4 : ℚ) ^ m := (sum_mul _ _ _).symm
      _ ≤ (2 : ℚ) ^ (ℓ - 1) * (1 / 4 : ℚ) ^ m :=
          mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ ≤ (2 : ℚ) ^ (2 * (m - 1)) * (1 / 4 : ℚ) ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hexp_le) (by positivity)
      _ = (4 : ℚ) ^ (m - 1) * ((1 / 4 : ℚ) ^ (m - 1) * (1 / 4 : ℚ)) := by
          rw [hpow4_lhs, hpow4_rhs]
      _ = ((4 : ℚ) * (1 / 4 : ℚ)) ^ (m - 1) * (1 / 4 : ℚ) := by rw [← mul_assoc, ← mul_pow]
      _ = 1 / 4 := by norm_num

private def raoMinFragments {X : Type*} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) (W : Finset X) : Finset (Finset X) :=
  Finset.univ.filter fun T =>
    Disjoint T W ∧ (W ∪ T) ∈ upperClosure H ∧
      ∀ T' ∈ T.ssubsets, (W ∪ T') ∉ upperClosure H

private theorem exists_raoMinFragment_subset {X : Type*} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {W S : Finset X} (hS : S ∈ H) :
    ∃ T ∈ raoMinFragments H W, T ⊆ S := by
  have hmem : S \ W ∈ (S \ W).powerset.filter (fun T => (W ∪ T) ∈ upperClosure H) := by
    refine mem_filter.2 ⟨mem_powerset.2 Subset.rfl, mem_filter.2 ⟨mem_univ _, S, hS, ?_⟩⟩
    intro x hx
    by_cases hxW : x ∈ W
    · exact mem_union_left _ hxW
    · exact mem_union_right _ (mem_sdiff.2 ⟨hx, hxW⟩)
  obtain ⟨T, hT, hTmin⟩ := exists_min_image
    ((S \ W).powerset.filter (fun T => (W ∪ T) ∈ upperClosure H)) Finset.card ⟨S \ W, hmem⟩
  have hTsub : T ⊆ S \ W := mem_powerset.1 (mem_filter.1 hT).left
  refine ⟨T, mem_filter.2 ⟨mem_univ _, disjoint_sdiff_self_left.mono_left hTsub,
    (mem_filter.1 hT).right, fun T' hT' hup => ?_⟩, hTsub.trans sdiff_subset⟩
  have hT'sub : T' ⊂ T := mem_ssubsets.1 hT'
  have hT'mem : T' ∈ (S \ W).powerset.filter (fun T => (W ∪ T) ∈ upperClosure H) :=
    mem_filter.2 ⟨mem_powerset.2 (hT'sub.subset.trans hTsub), hup⟩
  exact Nat.not_lt_of_ge (hTmin T' hT'mem) (card_lt_card hT'sub)

private theorem raoMinFragment_subset_witness {X : Type*} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {W T S : Finset X} (hT : T ∈ raoMinFragments H W)
    (hS : S ∈ H) (hsub : S ⊆ W ∪ T) : T ⊆ S := by
  obtain ⟨_, _, hmin⟩ := (mem_filter.1 hT).right
  set T' : Finset X := S \ W
  have hT'sub : T' ⊆ T := by
    intro a ha
    obtain ⟨haS, hanW⟩ := mem_sdiff.1 ha
    rcases mem_union.1 (hsub haS) with haW | haT
    · exact absurd haW hanW
    · exact haT
  have hT'up : W ∪ T' ∈ upperClosure H := by
    refine mem_filter.2 ⟨mem_univ _, S, hS, fun a ha => ?_⟩
    by_cases haW : a ∈ W
    · exact mem_union_left _ haW
    · exact mem_union_right _ (mem_sdiff.2 ⟨ha, haW⟩)
  have hTeq : T' = T := by
    by_contra hne
    exact hmin T' (mem_ssubsets.2 (Finset.ssubset_iff_subset_ne.2 ⟨hT'sub, hne⟩)) hT'up
  rw [← hTeq]
  exact sdiff_subset

private theorem ratInhomBernWt_odds_mul_prodWt {X : Type*} [Fintype X] [DecidableEq X]
    {q : X → ℚ} (hq : ∀ x, 0 ≤ q x) {a : ℚ} (ha : 0 < a) {W T : Finset X}
    (hdisj : Disjoint T W) :
    ratInhomBernWt (inhomOddsStep q a) W * ratProdWt q T =
      ratInhomBernWt (inhomOddsStep q a) (W ∪ T) * a ^ T.card := by
  set p₀ := inhomOddsStep q a
  have hident : ∀ x, (1 - p₀ x) * q x = a * p₀ x := fun x => by
    dsimp only [p₀, inhomOddsStep]
    have hpos : q x + a ≠ 0 := (add_pos_of_nonneg_of_pos (hq x) ha).ne'
    field_simp [hpos]; ring
  have hrem : Finset.univ \ W = (Finset.univ \ (W ∪ T)) ∪ T := by
    ext x; simp only [mem_sdiff, mem_univ, true_and, mem_union]
    have hd : x ∈ T → x ∉ W := fun h => disjoint_left.1 hdisj h
    tauto
  have hdisj_rem : Disjoint (Finset.univ \ (W ∪ T)) T :=
    disjoint_left.2 fun x hx1 hxT => (mem_sdiff.1 hx1).right (mem_union_right _ hxT)
  have hTprod : (∏ x ∈ T, (1 - p₀ x)) * (∏ x ∈ T, q x) = a ^ T.card * (∏ x ∈ T, p₀ x) := by
    rw [← prod_mul_distrib,
      show (∏ x ∈ T, (1 - p₀ x) * q x) = ∏ x ∈ T, (a * p₀ x) from
        prod_congr rfl fun x _ => hident x,
      prod_mul_distrib, prod_const]
  unfold ratInhomBernWt ratProdWt
  rw [hrem, prod_union hdisj_rem, prod_union hdisj.symm]
  calc
    (∏ x ∈ W, p₀ x) * ((∏ x ∈ Finset.univ \ (W ∪ T), (1 - p₀ x)) * ∏ x ∈ T, (1 - p₀ x)) *
        ∏ x ∈ T, q x
      = (∏ x ∈ W, p₀ x) * (∏ x ∈ Finset.univ \ (W ∪ T), (1 - p₀ x)) *
          ((∏ x ∈ T, (1 - p₀ x)) * ∏ x ∈ T, q x) := by ring
    _ = (∏ x ∈ W, p₀ x) * (∏ x ∈ Finset.univ \ (W ∪ T), (1 - p₀ x)) *
          (a ^ T.card * ∏ x ∈ T, p₀ x) := by rw [hTprod]
    _ = ((∏ x ∈ W, p₀ x) * ∏ x ∈ T, p₀ x) * (∏ x ∈ Finset.univ \ (W ∪ T), (1 - p₀ x)) *
          a ^ T.card := by ring

private theorem sum_powerset_gt_le_binomTailErr {X : Type*} {S : Finset X} {ℓ t : ℕ}
    (hS : S.card ≤ ℓ) {a : ℚ} (ha : 0 ≤ a) :
    ∑ T ∈ S.powerset.filter (fun T => t < T.card), a ^ T.card ≤ binomTailErr ℓ t a := by
  have hfib : ∑ T ∈ S.powerset.filter (fun T => t < T.card), a ^ T.card =
      ∑ r ∈ Icc (t + 1) S.card, (S.card.choose r : ℚ) * a ^ r := by
    refine (sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc (t + 1) S.card)
      (fun T hT => mem_Icc.2 ⟨(mem_filter.1 hT).right,
        card_le_card (mem_powerset.1 (mem_filter.1 hT).left)⟩) _).symm.trans ?_
    refine sum_congr rfl fun r hr => ?_
    have hrgt : t < r := (mem_Icc.1 hr).left
    have hflt : ({T ∈ S.powerset.filter (fun T => t < T.card) | T.card = r}) =
        S.powersetCard r := by
      ext T; simp only [mem_filter, mem_powerset, mem_powersetCard]
      exact ⟨fun ⟨⟨hs, _⟩, hc⟩ => ⟨hs, hc⟩, fun ⟨hs, hc⟩ => ⟨⟨hs, hc ▸ hrgt⟩, hc⟩⟩
    change ∑ T ∈ {T ∈ S.powerset.filter (fun T => t < T.card) | T.card = r}, _ = _
    rw [hflt, show (∑ T ∈ S.powersetCard r, a ^ T.card) = ∑ _T ∈ S.powersetCard r, a ^ r from
      sum_congr rfl fun T hT => by rw [(mem_powersetCard.1 hT).right],
      sum_const, card_powersetCard, nsmul_eq_mul]
  rw [hfib, binomTailErr]
  calc
    ∑ r ∈ Icc (t + 1) S.card, (S.card.choose r : ℚ) * a ^ r
      ≤ ∑ r ∈ Icc (t + 1) S.card, (ℓ.choose r : ℚ) * a ^ r :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
          (Nat.cast_le.2 (Nat.choose_le_choose r hS)) (pow_nonneg ha _)
    _ ≤ ∑ r ∈ Icc (t + 1) ℓ, (ℓ.choose r : ℚ) * a ^ r :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hS)
          fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha _)

private theorem sum_large_raoMinFragments_inhom_le {X : Type*} [Fintype X] [DecidableEq X]
    {ℓ t : ℕ} {H : Finset (Finset X)} (hℓ : ∀ S ∈ H, S.card ≤ ℓ)
    {q : X → ℚ} (hq : ∀ x, 0 ≤ q x) {a : ℚ} (ha : 0 < a) (D : Finset (Finset X)) :
    ∑ W ∈ D, ratInhomBernWt (inhomOddsStep q a) W *
      ∑ T ∈ (raoMinFragments H W).filter (fun T => t < T.card), ratProdWt q T ≤
    ratInhomBernProb (inhomOddsStep q a) (upperClosure H) * binomTailErr ℓ t a := by
  classical
  set p₀ := inhomOddsStep q a
  have hp0 : ∀ x, 0 ≤ p₀ x := fun x => div_nonneg (hq x) (add_pos_of_nonneg_of_pos (hq x) ha).le
  have hp1 : ∀ x, p₀ x ≤ 1 := fun x =>
    (div_le_one (add_pos_of_nonneg_of_pos (hq x) ha)).2 (by linarith)
  choose χ hχ_mem hχ_sub using fun (U : Finset X) (hU : U ∈ upperClosure H) =>
    (mem_filter.1 hU).right
  set S₁ := D.sigma fun W => (raoMinFragments H W).filter (fun T => t < T.card)
  set S₂ := (upperClosure H).attach.sigma fun U =>
    (χ U.val U.property).powerset.filter (fun T => t < T.card)
  let φ : (Σ _ : Finset X, Finset X) → Finset X × Finset X := fun x => (x.fst ∪ x.snd, x.snd)
  let ψ : (Σ U : {U // U ∈ upperClosure H}, Finset X) → Finset X × Finset X :=
    fun y => (y.fst.val, y.snd)
  let g : Finset X × Finset X → ℚ := fun z => ratInhomBernWt p₀ z.fst * a ^ z.snd.card
  have hφ_inj : Set.InjOn φ S₁ := fun x₁ hx₁ x₂ hx₂ heq => by
    have hm1 := (mem_filter.1 (mem_sigma.1 hx₁).right).left
    have hm2 := (mem_filter.1 (mem_sigma.1 hx₂).right).left
    rw [raoMinFragments] at hm1 hm2
    have hU : x₁.fst ∪ x₁.snd = x₂.fst ∪ x₂.snd := congrArg Prod.fst heq
    have hT : x₁.snd = x₂.snd := congrArg Prod.snd heq
    have hW : x₁.fst = x₂.fst := by
      rw [← union_sdiff_cancel_right (mem_filter.1 hm1).right.left.symm,
        ← union_sdiff_cancel_right (mem_filter.1 hm2).right.left.symm, hU, hT]
    exact Sigma.ext hW (heq_of_eq hT)
  have hψ_inj : Set.InjOn ψ S₂ := fun y₁ _ y₂ _ heq =>
    Sigma.ext (Subtype.ext (congrArg Prod.fst heq)) (heq_of_eq (congrArg Prod.snd heq))
  have him_sub : S₁.image φ ⊆ S₂.image ψ := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    obtain ⟨hTm, hTgt⟩ := mem_filter.1 (mem_sigma.1 hx).right
    have hTm' := hTm; rw [raoMinFragments] at hTm'
    have hUmem := (mem_filter.1 hTm').right.right.left
    exact mem_image.2 ⟨⟨⟨x.fst ∪ x.snd, hUmem⟩, x.snd⟩, mem_sigma.2 ⟨mem_attach _ _,
      mem_filter.2 ⟨mem_powerset.2
        (raoMinFragment_subset_witness hTm (hχ_mem _ hUmem) (hχ_sub _ hUmem)), hTgt⟩⟩, rfl⟩
  calc
    ∑ W ∈ D, ratInhomBernWt p₀ W *
        ∑ T ∈ (raoMinFragments H W).filter (fun T => t < T.card), ratProdWt q T
      = ∑ x ∈ S₁, g (φ x) := by
        rw [sum_sigma]; refine sum_congr rfl fun W _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun T hT => ?_
        have hTm := (mem_filter.1 hT).left; rw [raoMinFragments] at hTm
        exact ratInhomBernWt_odds_mul_prodWt hq ha (mem_filter.1 hTm).right.left
    _ = ∑ z ∈ S₁.image φ, g z := (sum_image hφ_inj).symm
    _ ≤ ∑ z ∈ S₂.image ψ, g z := sum_le_sum_of_subset_of_nonneg him_sub fun z _ _ =>
        mul_nonneg (ratInhomBernWt_nonneg hp0 hp1 z.fst) (pow_nonneg ha.le _)
    _ = ∑ U ∈ (upperClosure H).attach, ratInhomBernWt p₀ U.val *
          ∑ T ∈ (χ U.val U.property).powerset.filter (fun T => t < T.card), a ^ T.card := by
        rw [sum_image hψ_inj, sum_sigma]; exact sum_congr rfl fun _ _ => by rw [mul_sum]
    _ ≤ ∑ U ∈ (upperClosure H).attach, ratInhomBernWt p₀ U.val * binomTailErr ℓ t a :=
        sum_le_sum fun U _ => mul_le_mul_of_nonneg_left
          (sum_powerset_gt_le_binomTailErr (hℓ _ (hχ_mem U.val U.property)) ha.le)
          (ratInhomBernWt_nonneg hp0 hp1 U.val)
    _ = ratInhomBernProb p₀ (upperClosure H) * binomTailErr ℓ t a := by
        rw [← sum_mul, sum_attach (upperClosure H) (fun U => ratInhomBernWt p₀ U)]; rfl

private theorem disjoint_event_union_ge {X : Type*} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {t : ℕ} {p₀ pRem : X → ℚ}
    (hp₀0 : ∀ x, 0 ≤ p₀ x) (hp₀1 : ∀ x, p₀ x ≤ 1)
    (hpR0 : ∀ x, 0 ≤ pRem x) (hpR1 : ∀ x, pRem x ≤ 1) :
    ratInhomBernProb p₀ (upperClosure H) +
      ∑ W ∈ Finset.univ \ upperClosure H, ratInhomBernWt p₀ W *
        ratInhomBernProb pRem (upperClosure ((raoMinFragments H W).filter (fun T => T.card ≤ t))) ≤
    ratInhomBernProb (fun x => 1 - (1 - p₀ x) * (1 - pRem x)) (upperClosure H) := by
  have hptot : (fun x => 1 - (1 - p₀ x) * (1 - pRem x)) =
      (fun x => p₀ x + pRem x - p₀ x * pRem x) := funext fun x => by ring
  have hind : ratInhomBernProb (fun x => p₀ x + pRem x - p₀ x * pRem x) (upperClosure H) =
      ∑ W : Finset X, ratInhomBernWt (fun x => p₀ x + pRem x - p₀ x * pRem x) W *
        if W ∈ upperClosure H then (1 : ℚ) else 0 := by
    simp only [ratInhomBernProb, ratInhomBernWt, mul_ite, mul_one, mul_zero, sum_ite_mem,
      univ_inter]
  rw [hptot, hind,
    ← sum_ratInhomBernWt_union p₀ pRem (fun W => if W ∈ upperClosure H then 1 else 0)]
  conv_rhs => rw [← sum_sdiff (subset_univ (upperClosure H)), add_comm]
  refine add_le_add ?_ ?_
  · rw [ratInhomBernProb]
    refine sum_le_sum fun W₁ hW₁ => ?_
    have hall : ∀ W₂ : Finset X, (if W₁ ∪ W₂ ∈ upperClosure H then (1 : ℚ) else 0) = 1 :=
      fun W₂ => by
        simp only [upperClosure_upper H W₁ (W₁ ∪ W₂) hW₁ subset_union_left, ↓reduceIte]
    simp only [hall, mul_one]
    have huniv_pRem : ∑ W₂ : Finset X, ratInhomBernWt pRem W₂ = 1 := ratInhomBernProb_univ pRem
    rw [huniv_pRem, mul_one]
    exact le_rfl
  · refine sum_le_sum fun W₁ _ => mul_le_mul_of_nonneg_left ?_ (ratInhomBernWt_nonneg hp₀0 hp₀1 W₁)
    have hrw : ratInhomBernProb pRem
          (upperClosure ((raoMinFragments H W₁).filter (fun T => T.card ≤ t))) =
        ∑ W₂ : Finset X, ratInhomBernWt pRem W₂ *
          if W₂ ∈ upperClosure ((raoMinFragments H W₁).filter (fun T => T.card ≤ t))
          then (1 : ℚ) else 0 := by
      simp only [ratInhomBernProb, ratInhomBernWt, mul_ite, mul_one, mul_zero, sum_ite_mem,
        univ_inter]
    rw [hrw]
    refine sum_le_sum fun W₂ _ => mul_le_mul_of_nonneg_left ?_ (ratInhomBernWt_nonneg hpR0 hpR1 W₂)
    split_ifs with hmem hup
    · exact le_rfl
    · exfalso
      obtain ⟨T, hT, hTW₂⟩ := (mem_filter.1 hmem).right
      have hTm := (mem_filter.1 hT).left; rw [raoMinFragments] at hTm
      have hWT : W₁ ∪ T ∈ upperClosure H := (mem_filter.1 hTm).right.right.left
      exact hup (upperClosure_upper H (W₁ ∪ T) (W₁ ∪ W₂) hWT (union_subset_union_right hTW₂))
    · exact zero_le_one
    · exact le_rfl

private theorem coverCost_miss_split {X : Type*} [Fintype X] [DecidableEq X] {t : ℕ}
    {H : Finset (Finset X)} {q pRem : X → ℚ} (hq : ∀ x, 0 ≤ q x) {K c : ℚ}
    (hrem : ∀ H' : Finset (Finset X), (∀ T ∈ H', T.card ≤ t) →
      ∀ c' : ℚ, (∀ G : Finset (Finset X), (∀ T ∈ H', ∃ U ∈ G, U ⊆ T) →
        c' ≤ ∑ U ∈ G, ratProdWt q U) →
        c' ≤ K * ratInhomBernProb pRem (upperClosure H'))
    (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, ratProdWt q T)
    (W : Finset X) :
    c ≤ K * ratInhomBernProb pRem
          (upperClosure ((raoMinFragments H W).filter (fun T => T.card ≤ t))) +
        ∑ T ∈ (raoMinFragments H W).filter (fun T => t < T.card), ratProdWt q T := by
  classical
  set Hsm := (raoMinFragments H W).filter (fun T => T.card ≤ t)
  set Hlg := (raoMinFragments H W).filter (fun T => t < T.card)
  set covs := (Finset.univ : Finset (Finset (Finset X))).filter
    fun G => ∀ S ∈ Hsm, ∃ T ∈ G, T ⊆ S
  obtain ⟨Gopt, hGopt, hGmin⟩ := exists_min_image covs (fun G => ∑ T ∈ G, ratProdWt q T)
    ⟨Hsm, mem_filter.2 ⟨mem_univ _, fun S hS => ⟨S, hS, Subset.rfl⟩⟩⟩
  have hcomb : ∀ S ∈ H, ∃ T ∈ Gopt ∪ Hlg, T ⊆ S := fun S hS => by
    obtain ⟨T, hT, hTS⟩ := exists_raoMinFragment_subset (W := W) hS
    by_cases hle : T.card ≤ t
    · obtain ⟨T', hT', hT'T⟩ := (mem_filter.1 hGopt).right T (mem_filter.2 ⟨hT, hle⟩)
      exact ⟨T', mem_union_left _ hT', hT'T.trans hTS⟩
    · exact ⟨T, mem_union_right _ (mem_filter.2 ⟨hT, by omega⟩), hTS⟩
  have hu := sum_union_inter (s₁ := Gopt) (s₂ := Hlg) (f := ratProdWt q)
  have hi : 0 ≤ ∑ T ∈ Gopt ∩ Hlg, ratProdWt q T := sum_nonneg fun T _ => ratProdWt_nonneg hq T
  have hrem_le := hrem Hsm (fun T hT => (mem_filter.1 hT).right)
    (∑ T ∈ Gopt, ratProdWt q T) (fun G' hG' => hGmin G' (mem_filter.2 ⟨mem_univ _, hG'⟩))
  linarith [hcov (Gopt ∪ Hlg) hcomb]

/-- **Disjoint-Event Max-Multiplicative Inhomogeneous Rao / Park–Pham Step Theorem:**
splitting `2 ^ X` into `upperClosure H` and `univ \ upperClosure H` bounds the integral cover cost
`c` of an `ℓ`-bounded family `H` by `max (1 + binomTailErr ℓ t a) K` times the composed product
measure at `1 - (1 - inhomOddsStep q a x) * (1 - pRem x)`. -/
theorem inhom_coverCost_step_le {X : Type*} [Fintype X] [DecidableEq X] {ℓ t : ℕ}
    {H : Finset (Finset X)} (hℓ : ∀ S ∈ H, S.card ≤ ℓ)
    {q pRem : X → ℚ} (hq : ∀ x, 0 ≤ q x)
    (hpR0 : ∀ x, 0 ≤ pRem x) (hpR1 : ∀ x, pRem x ≤ 1)
    {a K c : ℚ} (ha : 0 < a)
    (hrem : ∀ H' : Finset (Finset X), (∀ T ∈ H', T.card ≤ t) →
      ∀ c' : ℚ, (∀ G : Finset (Finset X), (∀ T ∈ H', ∃ U ∈ G, U ⊆ T) →
        c' ≤ ∑ U ∈ G, ratProdWt q U) →
        c' ≤ K * ratInhomBernProb pRem (upperClosure H'))
    (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, ratProdWt q T) :
    c ≤ max (1 + binomTailErr ℓ t a) K *
      ratInhomBernProb (fun x => 1 - (1 - inhomOddsStep q a x) * (1 - pRem x))
        (upperClosure H) := by
  classical
  set p₀ := inhomOddsStep q a
  have hp₀0 : ∀ x, 0 ≤ p₀ x := fun x => div_nonneg (hq x) (add_pos_of_nonneg_of_pos (hq x) ha).le
  have hp₀1 : ∀ x, p₀ x ≤ 1 := fun x =>
    (div_le_one (add_pos_of_nonneg_of_pos (hq x) ha)).2 (by linarith)
  have herr0 : 0 ≤ binomTailErr ℓ t a :=
    sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha.le _)
  have hM0 : 0 ≤ max (1 + binomTailErr ℓ t a) K :=
    (by linarith : (0 : ℚ) ≤ 1 + binomTailErr ℓ t a).trans (le_max_left _ _)
  by_cases hH : H = ∅
  · subst hH
    have hc0 : c ≤ 0 := by
      simpa only [sum_empty] using hcov ∅ (fun _ h => absurd h (notMem_empty _))
    exact hc0.trans (mul_nonneg hM0 (sum_nonneg fun W _ =>
      ratInhomBernWt_nonneg (fun x => by nlinarith [hp₀0 x, hp₀1 x, hpR0 x, hpR1 x])
        (fun x => by nlinarith [hp₀0 x, hp₀1 x, hpR0 x, hpR1 x]) W))
  · have hc1 : c ≤ 1 := by
      simpa only [sum_singleton, ratProdWt, prod_empty] using
        hcov {∅} (fun _ _ => ⟨∅, mem_singleton_self _, empty_subset _⟩)
    let Hsm := fun W => (raoMinFragments H W).filter (fun T => T.card ≤ t)
    let Hlg := fun W => (raoMinFragments H W).filter (fun T => t < T.card)
    set A := ratInhomBernProb p₀ (upperClosure H)
    set B := ∑ W ∈ Finset.univ \ upperClosure H,
      ratInhomBernWt p₀ W * ratInhomBernProb pRem (upperClosure (Hsm W))
    have hc_eq : c = ∑ W ∈ upperClosure H, ratInhomBernWt p₀ W * c +
        ∑ W ∈ Finset.univ \ upperClosure H, ratInhomBernWt p₀ W * c := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ _),
        ← sum_mul, show ∑ W : Finset X, ratInhomBernWt p₀ W = 1 from ratInhomBernProb_univ p₀,
        one_mul]
    have hA_le : ∑ W ∈ upperClosure H, ratInhomBernWt p₀ W * c ≤ A := by
      simpa only [A, ratInhomBernProb, ratInhomBernWt, mul_one] using
        sum_le_sum fun W _ => mul_le_mul_of_nonneg_left hc1 (ratInhomBernWt_nonneg hp₀0 hp₀1 W)
    have hB_le : ∑ W ∈ Finset.univ \ upperClosure H, ratInhomBernWt p₀ W * c ≤
        K * B + ∑ W ∈ Finset.univ \ upperClosure H,
          ratInhomBernWt p₀ W * ∑ T ∈ Hlg W, ratProdWt q T := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun W _ => ?_
      have hW0 := ratInhomBernWt_nonneg hp₀0 hp₀1 W
      nlinarith [coverCost_miss_split hq hrem hcov W]
    have hlg := sum_large_raoMinFragments_inhom_le (t := t) hℓ hq ha (Finset.univ \ upperClosure H)
    have hA0 : 0 ≤ A := sum_nonneg fun W _ => ratInhomBernWt_nonneg hp₀0 hp₀1 W
    have hB0 : 0 ≤ B := sum_nonneg fun W _ => mul_nonneg (ratInhomBernWt_nonneg hp₀0 hp₀1 W)
      (sum_nonneg fun W₂ _ => ratInhomBernWt_nonneg hpR0 hpR1 W₂)
    have hM1 : 1 + binomTailErr ℓ t a ≤ max (1 + binomTailErr ℓ t a) K := le_max_left _ _
    have hM2 : K ≤ max (1 + binomTailErr ℓ t a) K := le_max_right _ _
    have hab := disjoint_event_union_ge (H := H) (t := t) hp₀0 hp₀1 hpR0 hpR1
    nlinarith

private theorem inhom_coverCost_zero_width_le {X : Type*} [Fintype X] [DecidableEq X]
    {H' : Finset (Finset X)} (h0 : ∀ T ∈ H', T.card ≤ 0) {q : X → ℚ}
    {K c' : ℚ} (hK : 1 ≤ K)
    (hc' : ∀ G : Finset (Finset X), (∀ T ∈ H', ∃ U ∈ G, U ⊆ T) →
      c' ≤ ∑ U ∈ G, ratProdWt q U) :
    c' ≤ K * ratInhomBernProb (fun _ => 0) (upperClosure H') := by
  by_cases hH' : H' = ∅
  · subst hH'
    have hc'0 : c' ≤ 0 := by
      simpa only [sum_empty] using hc' ∅ (fun _ h => absurd h (notMem_empty _))
    exact hc'0.trans (mul_nonneg (zero_le_one.trans hK)
      (sum_nonneg fun W _ => ratInhomBernWt_nonneg (fun _ => le_rfl) (fun _ => zero_le_one) W))
  · obtain ⟨S, hS⟩ := ne_empty_iff_nonempty.1 hH'
    have hSe : S = ∅ := card_eq_zero.1 (Nat.le_zero.1 (h0 S hS))
    have hc'1 : c' ≤ 1 := by
      simpa only [sum_singleton, ratProdWt, prod_empty] using
        hc' {∅} (fun _ _ => ⟨∅, mem_singleton_self _, empty_subset _⟩)
    have hU : upperClosure H' = Finset.univ := by
      ext W; simp only [upperClosure, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨S, hS, hSe ▸ empty_subset W⟩
    rw [hU, ratInhomBernProb_univ]; linarith

/-- **Single-Round Inhomogeneous Paley–Zygmund Cover-Cost Corollary (`t = 0`):**
setting `t = 0` and `pRem = 0` bounds `c` by `(1 + a) ^ ℓ * ratInhomBernProb (inhomOddsStep q a)
(upperClosure H)`. -/
theorem inhom_paleyZygmund_coverCost_le {X : Type*} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    {H : Finset (Finset X)} (hℓ : ∀ S ∈ H, S.card ≤ ℓ) {q : X → ℚ} (hq : ∀ x, 0 ≤ q x)
    {a c : ℚ} (ha : 0 < a)
    (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, ratProdWt q T) :
    c ≤ (1 + a) ^ ℓ * ratInhomBernProb (inhomOddsStep q a) (upperClosure H) := by
  have hstep := inhom_coverCost_step_le (t := 0) (K := 1) hℓ hq (fun _ => le_rfl)
    (fun _ => zero_le_one) ha (fun _ h0 _ hc' => inhom_coverCost_zero_width_le h0 le_rfl hc') hcov
  have hpt : (fun x => 1 - (1 - inhomOddsStep q a x) * (1 - (0 : ℚ))) = inhomOddsStep q a :=
    funext fun x => by ring
  have htail : 1 + binomTailErr ℓ 0 a = (1 + a) ^ ℓ := by
    rw [add_comm (1 : ℚ) a, add_pow]
    have hsplit : range (ℓ + 1) = insert 0 (Icc 1 ℓ) := by
      ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
    simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      binomTailErr]
    congr 1; refine sum_congr rfl fun r _ => by ring
  have h1a : 1 ≤ (1 + a) ^ ℓ := one_le_pow₀ (by linarith)
  rw [hpt, htail, max_eq_left h1a] at hstep
  exact hstep

private theorem inhom_halving_rounds_le {X : Type*} [Fintype X] [DecidableEq X] :
    ∀ w : ℕ, ∀ {H : Finset (Finset X)}, (∀ S ∈ H, S.card ≤ w) →
      ∀ {q : X → ℚ}, (∀ x, 0 ≤ q x) →
      ∀ {c : ℚ}, (∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
        c ≤ ∑ T ∈ G, ratProdWt q T) →
      c ≤ (5 / 4 : ℚ) * ratInhomBernProb
        (fun x => 1 - (1 - inhomOddsStep q (1 / 4) x) ^ raoRounds w) (upperClosure H) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro H hw q hq c hcov
    rcases w with _ | w
    · simp only [raoRounds, pow_zero, sub_self]
      exact inhom_coverCost_zero_width_le hw (by norm_num) hcov
    · set p₀ := inhomOddsStep q (1 / 4)
      have hp₀0 : ∀ x, 0 ≤ p₀ x := fun x => div_nonneg (hq x) (by linarith [hq x])
      have hp₀1 : ∀ x, p₀ x ≤ 1 := fun x => (div_le_one (by linarith [hq x])).2 (by linarith)
      set pRem := fun x => 1 - (1 - p₀ x) ^ raoRounds ((w + 1) / 2)
      have hpR0 : ∀ x, 0 ≤ pRem x := fun x =>
        sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 (hp₀1 x)) (sub_le_self 1 (hp₀0 x)))
      have hpR1 : ∀ x, pRem x ≤ 1 := fun x =>
        sub_le_self 1 (pow_nonneg (sub_nonneg.2 (hp₀1 x)) _)
      have hstep := inhom_coverCost_step_le (t := (w + 1) / 2) (K := 5 / 4) hw hq hpR0 hpR1
        (by norm_num : (0 : ℚ) < 1 / 4)
        (fun H' hH' c' hc' => ih ((w + 1) / 2) (by omega) hH' hq hc') hcov
      have hmax : max (1 + binomTailErr (w + 1) ((w + 1) / 2) (1 / 4)) (5 / 4) = 5 / 4 :=
        max_eq_right (by linarith [binomTailErr_halving_quarter_le (w + 1)])
      have hpt : (fun x => 1 - (1 - p₀ x) * (1 - pRem x)) =
          (fun x => 1 - (1 - p₀ x) ^ raoRounds (w + 1)) := funext fun x => by
        rw [raoRounds_succ, pow_succ']; dsimp only [pRem]; ring
      rw [hmax, hpt] at hstep
      exact hstep

/-- **Multi-Round `C = 4` Inhomogeneous Rao / Park–Pham Cover-Cost Bound (`5 / 4` factor):**
for any coordinate profile `q : X → ℚ` (`0 ≤ q x`) and `w`-bounded family `H`, every uniform lower
bound `c` on integral `q`-covers obeys
`c ≤ (5 / 4) * ratInhomBernProb (fun x => 1 - (1 / (4 * q x + 1)) ^ (⌊log₂ w⌋ + 1))
(upperClosure H)`. -/
theorem inhom_halving_coverCost_le {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q : X → ℚ} (hq : ∀ x, 0 ≤ q x)
    {c : ℚ} (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, ratProdWt q T) :
    c ≤ (5 / 4 : ℚ) * ratInhomBernProb
      (fun x => 1 - (1 / (4 * q x + 1)) ^ (Nat.log 2 w + 1)) (upperClosure H) := by
  have hmain := inhom_halving_rounds_le w hw hq hcov
  have h1sub : ∀ x, 1 - inhomOddsStep q (1 / 4) x = 1 / (4 * q x + 1) := fun x => by
    dsimp only [inhomOddsStep]
    rw [one_sub_div (by linarith [hq x]),
      div_eq_div_iff (by linarith [hq x]) (by linarith [hq x])]
    ring
  have hinv0 : ∀ x, 0 ≤ 1 / (4 * q x + 1) := fun x =>
    div_nonneg zero_le_one (by linarith [hq x])
  have hinv1 : ∀ x, 1 / (4 * q x + 1) ≤ 1 := fun x =>
    (div_le_one (by linarith [hq x])).2 (by linarith [hq x])
  have hmono := ratInhomBernProb_mono_p (upperClosure_upper H)
    (p₁ := fun x => 1 - (1 - inhomOddsStep q (1 / 4) x) ^ raoRounds w)
    (p₂ := fun x => 1 - (1 / (4 * q x + 1)) ^ (Nat.log 2 w + 1))
    (fun x => by rw [h1sub x]; exact sub_nonneg.2 (pow_le_one₀ (hinv0 x) (hinv1 x)))
    (fun x => by
      rw [h1sub x]
      exact sub_le_sub_left
        (pow_le_pow_of_le_one (hinv0 x) (hinv1 x) (raoRounds_le_log_succ w)) 1)
    (fun x => sub_le_self 1 (pow_nonneg (hinv0 x) _))
  exact hmain.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))

private theorem one_sub_inv_pow_le_min {u : ℚ} (hu : 0 ≤ u) (k : ℕ) :
    1 - (1 / (4 * u + 1)) ^ k ≤ min 1 (4 * (k : ℚ) * u) := by
  set r₀ : ℚ := (4 * u) / (4 * u + 1)
  have hden : 0 < 4 * u + 1 := by linarith
  have hr₀0 : 0 ≤ r₀ := div_nonneg (by linarith) hden.le
  have hr₀1 : r₀ ≤ 1 := (div_le_one hden).2 (by linarith)
  have h1mr : 1 - r₀ = 1 / (4 * u + 1) := by
    simp only [r₀]; field_simp [hden.ne']; ring
  have hr₀_le : r₀ ≤ 4 * u := div_le_self (by linarith) (by linarith)
  rw [← h1mr]
  refine le_min (sub_le_self 1 (pow_nonneg (sub_nonneg.2 hr₀1) _)) ?_
  calc 1 - (1 - r₀) ^ k
      ≤ (k : ℚ) * r₀ := one_sub_pow_le_mul hr₀0 hr₀1 k
    _ ≤ (k : ℚ) * (4 * u) := mul_le_mul_of_nonneg_left hr₀_le (Nat.cast_nonneg _)
    _ = 4 * (k : ℚ) * u := by ring

/-- **Clamped `C = 4` Inhomogeneous Cover-Cost Corollary:**
`c ≤ (5 / 4) * ratInhomBernProb (fun x => min 1 (4 * (⌊log₂ w⌋ + 1) * q x)) (upperClosure H)`. -/
theorem inhom_halving_coverCost_le_min {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q : X → ℚ} (hq : ∀ x, 0 ≤ q x)
    {c : ℚ} (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, ratProdWt q T) :
    c ≤ (5 / 4 : ℚ) * ratInhomBernProb
      (fun x => min 1 (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q x)) (upperClosure H) := by
  have hmain := inhom_halving_coverCost_le hw hq hcov
  have hmono := ratInhomBernProb_mono_p (upperClosure_upper H)
    (fun x => sub_nonneg.2 (pow_le_one₀ (div_nonneg zero_le_one (by linarith [hq x]))
      ((div_le_one (by linarith [hq x])).2 (by linarith [hq x]))))
    (fun x => one_sub_inv_pow_le_min (hq x) (Nat.log 2 w + 1))
    (fun _ => min_le_left _ _)
  exact hmain.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))

/-! ### 3. Homogeneous `C = 4` Specializations and `t`-Round Spread Amplification -/

/-- **Zero-`Real` `C = 4` Rao Coding-Fragmentation Threshold Theorem:**
if every integral cover `G` of a `w`-bounded family `H` satisfies `c ≤ ∑ T ∈ G, q ^ #T` (`0 ≤ q`),
then `c ≤ (5 / 4) * ratBernProb (1 - (1 / (1 + 4 * q)) ^ (Nat.log 2 w + 1)) (upperClosure H)`. -/
theorem rao_coverCost_le {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q c : ℚ} (hq : 0 ≤ q)
    (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, q ^ T.card) :
    c ≤ (5 / 4 : ℚ) *
      ratBernProb (1 - (1 / (1 + 4 * q)) ^ (Nat.log 2 w + 1)) (upperClosure H) := by
  have h := inhom_halving_coverCost_le hw (q := fun _ => q) (fun _ => hq) fun G hG => by
    simpa only [ratProdWt, prod_const] using hcov G hG
  rw [ratInhomBernProb_const] at h
  simpa only [add_comm (4 * q) 1] using h

/-- **Clamped `min 1 (4 * (Nat.log 2 w + 1) * q)` Corollary of `rao_coverCost_le`.** -/
theorem rao_coverCost_le_min {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q c : ℚ} (hq : 0 ≤ q)
    (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, q ^ T.card) :
    c ≤ (5 / 4 : ℚ) *
      ratBernProb (min 1 (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) := by
  have h := inhom_halving_coverCost_le_min hw (q := fun _ => q) (fun _ => hq) fun G hG => by
    simpa only [ratProdWt, prod_const] using hcov G hG
  rwa [ratInhomBernProb_const] at h

private theorem one_le_coverCost_of_isRatFracSpread {X : Type*} [DecidableEq X]
    {q : ℚ} {H : Finset (Finset X)} (hsp : IsRatFracSpread q H)
    {G : Finset (Finset X)} (hG : ∀ S ∈ H, ∃ T ∈ G, T ⊆ S) :
    (1 : ℚ) ≤ ∑ T ∈ G, q ^ T.card := by
  obtain ⟨ν, hν0, hν1, hνsp⟩ := hsp
  calc
    (1 : ℚ) = ∑ S ∈ H, ν S := hν1.symm
    _ ≤ ∑ S ∈ H, ∑ T ∈ G with T ⊆ S, ν S := by
        refine sum_le_sum fun S hS => ?_
        obtain ⟨T, hTG, hTS⟩ := hG S hS
        exact single_le_sum (fun _ _ => hν0 S hS) (mem_filter.2 ⟨hTG, hTS⟩)
    _ = ∑ T ∈ G, ∑ S ∈ H with T ⊆ S, ν S := by
        simp only [sum_filter]
        exact sum_comm
    _ ≤ ∑ T ∈ G, q ^ T.card := sum_le_sum fun T _ => hνsp T

/-- **Single-Pass `C = 4` Fractional Spread Lemma (`hit ≥ 4 / 5 = 80%`).** -/
theorem rao_ratBernProb_ge_of_isRatFracSpread {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q : ℚ} (hq : 0 ≤ q)
    (hsp : IsRatFracSpread q H) :
    (4 / 5 : ℚ) ≤
      ratBernProb (min 1 (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) := by
  have hmain := rao_coverCost_le_min hw hq fun _ hG => one_le_coverCost_of_isRatFracSpread hsp hG
  linarith

/-- **Rao Coding-Theoretic Random-Set Hitting Bound (`hit ≥ 4 / 5` at `C = 4`)** for any
nonempty `κ`-spread family `F` of sets of size at most `w` (`0 < κ`), in exact rational
`1 - (κ / (κ + 4)) ^ (Nat.log 2 w + 1)` density form. -/
theorem rao_ratBernProb_ge_of_isRatSpread {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {F : Finset (Finset X)} (hne : F.Nonempty) (hw : ∀ S ∈ F, S.card ≤ w)
    {κ : ℚ} (hκ : 0 < κ) (hsp : IsRatSpread κ F) :
    (4 / 5 : ℚ) ≤
      ratBernProb (1 - (κ / (κ + 4)) ^ (Nat.log 2 w + 1)) (upperClosure F) := by
  have hfrac := isRatFracSpread_of_isRatSpread hne hκ hsp
  have hmain := rao_coverCost_le hw (inv_nonneg.2 hκ.le)
    fun _ hG => one_le_coverCost_of_isRatFracSpread hfrac hG
  have hpeq : 1 / (1 + 4 * κ⁻¹) = κ / (κ + 4) := by
    field_simp [hκ.ne']
  rw [hpeq] at hmain
  linarith

/-- **Multi-Pass `C = 4` Rao Hitting Bound (`miss ≤ (1 / 5) ^ t`):**
if `F` is nonempty, `w`-bounded, and `κ`-spread (`0 < κ`), and `t` rounds satisfy
`4 * t * (Nat.log 2 w + 1) ≤ α * κ` with `α ≤ 1`, then a `p = α` random subset misses `F` with
probability at most `(1 / 5) ^ t`. -/
theorem rao_spread_miss_prob_le {X : Type*} [Fintype X] [DecidableEq X] {w t : ℕ}
    {F : Finset (Finset X)} (hne : F.Nonempty) (hw : ∀ S ∈ F, S.card ≤ w)
    {α κ : ℚ} (hα1 : α ≤ 1) (hκ : 0 < κ) (hsp : IsRatSpread κ F)
    (hthresh : ((4 * t * (Nat.log 2 w + 1) : ℕ) : ℚ) ≤ α * κ) :
    1 - ratBernProb α (upperClosure F) ≤ (1 / 5 : ℚ) ^ t := by
  have hq0 : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.le
  set p₁ : ℚ := min 1 (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹)
  have hp₁0 : 0 ≤ p₁ := le_min zero_le_one (by positivity)
  have hp₁1 : p₁ ≤ 1 := min_le_left _ _
  have hpass : (4 / 5 : ℚ) ≤ ratBernProb p₁ (upperClosure F) :=
    rao_ratBernProb_ge_of_isRatFracSpread hw hq0 (isRatFracSpread_of_isRatSpread hne hκ hsp)
  set pt : ℚ := 1 - (1 - p₁) ^ t
  have hpt0 : 0 ≤ pt := sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hp₁1) (by linarith))
  have hptle : pt ≤ α := by
    have hmul : (t : ℚ) * (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹) ≤ α := by
      have hcast : ((4 * t * (Nat.log 2 w + 1) : ℕ) : ℚ) =
          4 * (t : ℚ) * ((Nat.log 2 w + 1 : ℕ) : ℚ) := by
        push_cast; ring
      have hle' : 4 * (t : ℚ) * ((Nat.log 2 w + 1 : ℕ) : ℚ) ≤ α * κ := hcast ▸ hthresh
      calc
        (t : ℚ) * (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹)
          = (4 * (t : ℚ) * ((Nat.log 2 w + 1 : ℕ) : ℚ)) * κ⁻¹ := by ring
        _ ≤ (α * κ) * κ⁻¹ := mul_le_mul_of_nonneg_right hle' hq0
        _ = α := mul_inv_cancel_right₀ hκ.ne' α
    calc
      pt ≤ (t : ℚ) * p₁ := one_sub_pow_le_mul hp₁0 hp₁1 t
      _ ≤ (t : ℚ) * (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      _ ≤ α := hmul
  have hmono := ratBernProb_mono_p (upperClosure_upper F) hpt0 hptle hα1
  have hmiss := ratBernProb_iter_miss_le (upperClosure_upper F) hp₁0 hp₁1 t
  have hmiss1 : 1 - ratBernProb p₁ (upperClosure F) ≤ 1 / 5 := by linarith
  have hmiss0 : 0 ≤ 1 - ratBernProb p₁ (upperClosure F) :=
    sub_nonneg.2 (ratBernProb_le_one hp₁0 hp₁1 _)
  have hpow : (1 - ratBernProb p₁ (upperClosure F)) ^ t ≤ (1 / 5 : ℚ) ^ t :=
    pow_le_pow_left₀ hmiss0 hmiss1 t
  linarith

end Cslib.SetFamily
