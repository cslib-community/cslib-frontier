/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.ImprovedSunflower
public import CslibFrontier.Foundations.Combinatorics.SetFamily.SpreadLemmaAndSunflowerBound
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Log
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
`CslibFrontier.Foundations.Combinatorics.SetFamily.SpreadLemmaAndSunflowerBound`) to `ℝ`-valued
`p`-biased product measures (`pBiasedMeasure` and `Cslib.bernoulliSubsetPMF`), `q`-small covers
(`IsCover`, `coverCost`, `IsSmall`), and `ℝ`-valued fractional `q`-spreadness
(`IsFractionalSpread`):

1. **Shared upward closure:** Re-exports `Cslib.SetFamily.upperClosure` as
   `Cslib.Threshold.upperClosure` with zero duplicate definition.
2. **Real cover-cost threshold (`coverCost_sub_le_pBiasedMeasure`):** Approximating `q, c : ℝ` from
   below in `ℚ` via `exists_rat_btwn` lifts `Cslib.SetFamily.rat_coverCost_sub_le_ratBernProb` to
   arbitrary real `0 ≤ q` and `c : ℝ`:
   `c - 21 / 50 ≤ pBiasedMeasure (min 1 (10 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`.
3. **Sharpened Kahn–Kalai (`C = 20`) & FKNP (`C = 10`) corollaries:**
   - Every `ℓ`-bounded family that is not `q`-small (`¬ IsSmall q H`) satisfies
     `1 / 2 < pBiasedMeasure (min 1 (20 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`
     (`Cslib.Threshold.kahnKalai_threshold_le`, after [ParkPham2024, Theorem 1.1] and
     [KahnKalai2007, Conjecture 1]).
   - Every `ℓ`-bounded fractionally `q`-spread family satisfies
     `29 / 50 ≤ pBiasedMeasure (min 1 (10 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`
     (`Cslib.Threshold.spread_threshold_ge`, after [FrankstonKahnNarayananPark2021, Theorem 1.6]),
     and iterating `ℓ` layers yields `1 - (21 / 50) ^ ℓ ≤ pBiasedMeasure α (upperClosure H)`
     (`Cslib.Threshold.pBiasedMeasure_upperClosure_ge_of_iterated_spread`, after
     [AlweissLovettWuZhang2021, Theorem 1.9]).

## Main definitions

* `Cslib.Threshold.IsCover`: cover relation `∀ S ∈ H, ∃ T ∈ G, T ⊆ S` [ParkPham2024, §1].
* `Cslib.Threshold.coverCost`: real `q`-cover cost `∑ T ∈ G, q ^ #T` [ParkPham2024, §1].
* `Cslib.Threshold.IsSmall`: `q`-smallness `∃ G, IsCover G H ∧ coverCost q G ≤ 1 / 2`
  [KahnKalai2007, §1].
* `Cslib.Threshold.IsFractionalSpread`: real distributional `q`-spreadness
  [FrankstonKahnNarayananPark2021, §1].
* `Cslib.Threshold.pBiasedMeasure`: `ℝ`-valued `p`-biased product measure on finite subsets of `X`.

## Main results

* `Cslib.Threshold.isFractionalSpread_inv_of_isSpread`: uniform `κ`-spreadness (`Cslib.IsSpread`)
  implies fractional `κ⁻¹`-spreadness (`IsFractionalSpread`).
* `Cslib.Threshold.pBiasedMeasure_eq_sum_bernoulliSubsetPMF`: equality of `pBiasedMeasure` with
  `Cslib.bernoulliSubsetPMF` on `p ∈ [0, 1]`.
* `Cslib.Threshold.pBiasedMeasure_upperClosure_mono`: monotonicity of `pBiasedMeasure` on upward
  closures for `0 ≤ p₁ ≤ p₂ ≤ 1`.
* `Cslib.Threshold.coverCost_sub_le_pBiasedMeasure`: single-pass `C = 10` real cover-cost threshold
  bound `c - 21 / 50 ≤ pBiasedMeasure (min 1 (10 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`.
* `Cslib.Threshold.kahnKalai_threshold_le`: **Kahn–Kalai conjecture (`C = 20`)** — every `ℓ`-bounded
  family that is not `q`-small satisfies
  `1 / 2 < pBiasedMeasure (min 1 (20 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`.
* `Cslib.Threshold.one_le_coverCost_of_isFractionalSpread`: every cover of a fractionally `q`-spread
  family has `q`-cost at least `1`.
* `Cslib.Threshold.spread_threshold_ge`: **FKNP `q`-spread threshold theorem (`C = 10`)** — every
  `ℓ`-bounded fractionally `q`-spread family satisfies
  `29 / 50 ≤ pBiasedMeasure (min 1 (10 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`.
* `Cslib.Threshold.pBiasedMeasure_upperClosure_ge_of_iterated_spread`: iterated-layer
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

open Finset

export Cslib.SetFamily (upperClosure)

/-! ### Section 1: Core definitions and `p`-biased product law over `ℝ` -/

section Definitions

variable {X : Type*}

/-- `G` covers `H` if every member of `H` contains some member of `G` [ParkPham2024, §1]. -/
@[expose] def IsCover (G H : Finset (Finset X)) : Prop :=
  ∀ S ∈ H, ∃ T ∈ G, T ⊆ S

/-- The `q`-cover cost `∑ T ∈ G, q ^ #T` of a cover `G` [ParkPham2024, §1]. -/
@[expose] def coverCost (q : ℝ) (G : Finset (Finset X)) : ℝ :=
  ∑ T ∈ G, q ^ T.card

/-- `H` is `q`-small if it admits a cover of `q`-cost at most `1 / 2` [KahnKalai2007, §1],
[ParkPham2024, §1]. -/
@[expose] def IsSmall (q : ℝ) (H : Finset (Finset X)) : Prop :=
  ∃ G : Finset (Finset X), IsCover G H ∧ coverCost q G ≤ 1 / 2

/-- `H` is fractionally `q`-spread if there is a probability distribution `ν` on `H` assigning
total mass at most `q ^ #T` to `{S ∈ H | T ⊆ S}` for every `T ⊆ X`
[FrankstonKahnNarayananPark2021, §1]. -/
@[expose] def IsFractionalSpread [DecidableEq X] (q : ℝ) (H : Finset (Finset X)) : Prop :=
  ∃ ν : Finset X → ℝ, (∀ S, 0 ≤ ν S) ∧ (∑ S ∈ H, ν S = 1) ∧
    ∀ T : Finset X, ∑ S ∈ H.filter (T ⊆ ·), ν S ≤ q ^ T.card

/-- The `p`-biased product measure `μ_p(F) = ∑ A ∈ F, p ^ #A * (1 - p) ^ (|X| - #A)` on subsets
of a finite ground type `X`. -/
@[expose] def pBiasedMeasure [Fintype X] (p : ℝ) (F : Finset (Finset X)) : ℝ :=
  ∑ A ∈ F, p ^ A.card * (1 - p) ^ (Fintype.card X - A.card)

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

/-- On `p ∈ [0, 1]`, `pBiasedMeasure p F` agrees with the total `Cslib.bernoulliSubsetPMF`
probability of `F`. -/
theorem pBiasedMeasure_eq_sum_bernoulliSubsetPMF [Fintype X]
    (p : Set.Icc (0 : ℝ) 1) (F : Finset (Finset X)) :
    pBiasedMeasure (p : ℝ) F = ∑ A ∈ F, (Cslib.bernoulliSubsetPMF p A).toReal :=
  Finset.sum_congr rfl fun A _ => (Cslib.bernoulliSubsetPMF_apply p A).symm

end Definitions

section PBiasedBasics

variable {X : Type*} [Fintype X]

private def pWeight (p : ℝ) (A : Finset X) : ℝ :=
  p ^ A.card * (1 - p) ^ (Fintype.card X - A.card)

private theorem pWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset X) :
    0 ≤ pWeight p A :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

private theorem pWeight_eq_prod [DecidableEq X] (p : ℝ) (A : Finset X) :
    pWeight p A = ∏ x : X, if x ∈ A then p else 1 - p := by
  rw [pWeight, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun x : X => x ∈ A).card = A.card := by
    congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
  have h2 : (Finset.univ.filter fun x : X => x ∉ A).card = Fintype.card X - A.card := by
    rw [← Finset.card_univ, ← Finset.card_sdiff_of_subset (Finset.subset_univ A)]
    congr 1; ext x; simp only [mem_filter, mem_univ, true_and, mem_sdiff]
  rw [h1, h2]

private def finsetEquivBool [DecidableEq X] : Finset X ≃ (X → Bool) where
  toFun A x := decide (x ∈ A)
  invFun f := Finset.univ.filter fun x => f x = true
  left_inv A := by ext x; simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq]
  right_inv f := by
    funext x
    cases h : f x <;> simp only [h, mem_filter, mem_univ, true_and, reduceCtorEq, decide_false,
      decide_true]

private theorem sum_pWeight (p : ℝ) : ∑ A : Finset X, pWeight p A = 1 := by
  classical
  have h : ∑ A : Finset X, pWeight p A =
      ∑ f : X → Bool, ∏ x : X, if f x = true then p else 1 - p := by
    refine Fintype.sum_equiv finsetEquivBool _ _ fun A => ?_
    rw [pWeight_eq_prod]
    exact Finset.prod_congr rfl fun x _ => by simp only [finsetEquivBool, Equiv.coe_fn_mk,
      decide_eq_true_eq]
  rw [h, ← Fintype.prod_sum (fun (_ : X) (b : Bool) => if b = true then p else 1 - p)]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, add_sub_cancel]

private theorem pBiasedMeasure_univ (p : ℝ) :
    pBiasedMeasure p (Finset.univ : Finset (Finset X)) = 1 :=
  sum_pWeight p

private theorem pBiasedMeasure_eq_sum_ite [DecidableEq X] (p : ℝ) (F : Finset (Finset X)) :
    pBiasedMeasure p F = ∑ A : Finset X, pWeight p A * if A ∈ F then (1 : ℝ) else 0 := by
  simp only [pBiasedMeasure, pWeight, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]

private theorem pBiasedMeasure_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset (Finset X)) : pBiasedMeasure p F ≤ 1 := by
  rw [← pBiasedMeasure_univ (X := X) p]
  exact Finset.sum_le_univ_sum_of_nonneg fun A => pWeight_nonneg hp0 hp1 A

private theorem pBiasedMeasure_ratCast (p : ℚ) (F : Finset (Finset X)) :
    pBiasedMeasure (p : ℝ) F = (Cslib.SetFamily.ratBernProb p F : ℝ) := by
  simp only [pBiasedMeasure, Cslib.SetFamily.ratBernProb]
  push_cast
  rfl

variable [DecidableEq X]

private theorem sum_pWeight_mul_pWeight_union (p₁ p₂ : ℝ) (g : Finset X → ℝ) :
    ∑ W : Finset X, pWeight p₁ W * ∑ U : Finset X, pWeight p₂ U * g (W ∪ U) =
      ∑ Z : Finset X, pWeight (1 - (1 - p₁) * (1 - p₂)) Z * g Z := by
  have hfiber (Z : Finset X) :
      ∑ W : Finset X, ∑ U : Finset X,
          (if W ∪ U = Z then pWeight p₁ W * pWeight p₂ U else 0) =
        pWeight (1 - (1 - p₁) * (1 - p₂)) Z := by
    have hbij :
        ∑ W : Finset X, ∑ U : Finset X,
            (if W ∪ U = Z then pWeight p₁ W * pWeight p₂ U else 0) =
          ∑ f : X → Bool × Bool,
            ∏ x : X,
              if ((f x).fst || (f x).snd) = decide (x ∈ Z) then
                (if (f x).fst = true then p₁ else 1 - p₁) *
                  (if (f x).snd = true then p₂ else 1 - p₂)
              else 0 := by
      let ePair : Finset X × Finset X ≃ (X → Bool × Bool) :=
        { toFun := fun p x => (decide (x ∈ p.fst), decide (x ∈ p.snd))
          invFun := fun f =>
            (Finset.univ.filter fun x => (f x).fst = true,
             Finset.univ.filter fun x => (f x).snd = true)
          left_inv := fun ⟨W, U⟩ => by
            ext x <;> simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq]
          right_inv := fun f => by
            funext x
            ext <;> cases h : (f x).fst <;> cases h' : (f x).snd <;>
              simp only [h, h', mem_filter, mem_univ, true_and, reduceCtorEq, decide_false,
                decide_true] }
      rw [← Fintype.sum_prod_type (f := fun p : Finset X × Finset X =>
        if p.fst ∪ p.snd = Z then pWeight p₁ p.fst * pWeight p₂ p.snd else 0)]
      refine Fintype.sum_equiv ePair _ _ fun ⟨W, U⟩ => ?_
      by_cases hU : W ∪ U = Z
      · simp only [hU, ↓reduceIte]
        rw [pWeight_eq_prod, pWeight_eq_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => ?_
        have hx : (decide (x ∈ W) || decide (x ∈ U)) = decide (x ∈ Z) := by
          rw [← hU]
          by_cases hW : x ∈ W <;> by_cases hU' : x ∈ U <;>
            simp only [mem_union, hW, hU', or_self, or_true, true_or, decide_true, decide_false,
              Bool.or_self, Bool.true_or, Bool.false_or]
        simp only [ePair, Equiv.coe_fn_mk, hx, ↓reduceIte, decide_eq_true_eq]
      · simp only [hU, ↓reduceIte]
        have hex : ∃ x : X, (decide (x ∈ W) || decide (x ∈ U)) ≠ decide (x ∈ Z) := by
          by_contra hall
          apply hU
          ext x
          have hx := not_ne_iff.1 (fun hne => hall ⟨x, hne⟩)
          by_cases hW : x ∈ W <;> by_cases hU' : x ∈ U <;> by_cases hZ : x ∈ Z <;>
            simp only [hW, hU', hZ, decide_true, decide_false, Bool.or_self, Bool.true_or,
              Bool.false_or, reduceCtorEq] at hx ⊢ <;> simp only [mem_union, hW, hU', or_self,
                or_true, true_or]
        obtain ⟨x₀, hx₀⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ x₀)
          (by simp only [ePair, Equiv.coe_fn_mk, hx₀, ↓reduceIte])).symm
    rw [hbij, ← Fintype.prod_sum (fun (x : X) (b : Bool × Bool) =>
        if (b.fst || b.snd) = decide (x ∈ Z) then
          (if b.fst = true then p₁ else 1 - p₁) * (if b.snd = true then p₂ else 1 - p₂)
        else 0), pWeight_eq_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    by_cases hx : x ∈ Z
    · simp only [hx, decide_true, Bool.or_true, Bool.or_false, ↓reduceIte, Bool.false_eq_true]
      ring
    · simp only [hx, decide_false, Bool.or_true, Bool.or_false, ↓reduceIte, Bool.false_eq_true,
        reduceCtorEq, zero_add, add_zero]
      ring
  calc ∑ W : Finset X, pWeight p₁ W * ∑ U : Finset X, pWeight p₂ U * g (W ∪ U)
      = ∑ W : Finset X, ∑ U : Finset X,
          ∑ Z : Finset X, if W ∪ U = Z then pWeight p₁ W * pWeight p₂ U * g Z else 0 := by
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.sum_eq_single (W ∪ U)]
        · simp only [↓reduceIte, mul_assoc]
        · intro Z _ hZ
          have hne : W ∪ U ≠ Z := hZ.symm
          simp only [hne, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ Z : Finset X,
          (∑ W : Finset X, ∑ U : Finset X,
            if W ∪ U = Z then pWeight p₁ W * pWeight p₂ U else 0) * g Z := by
        conv_lhs => enter [2, W]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Z _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
    _ = ∑ Z : Finset X, pWeight (1 - (1 - p₁) * (1 - p₂)) Z * g Z := by
        simp_rw [hfiber]

/-- Monotonicity of `pBiasedMeasure` on upward closures: if `0 ≤ p₁ ≤ p₂ ≤ 1`, then
`pBiasedMeasure p₁ (upperClosure H) ≤ pBiasedMeasure p₂ (upperClosure H)`. -/
theorem pBiasedMeasure_upperClosure_mono (H : Finset (Finset X)) {p₁ p₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (hle : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) :
    pBiasedMeasure p₁ (upperClosure H) ≤ pBiasedMeasure p₂ (upperClosure H) := by
  by_cases h1 : p₁ = 1
  · have h2 : p₂ = 1 := le_antisymm hp₂ (h1 ▸ hle)
    rw [h1, h2]
  · have h1sub : 0 < 1 - p₁ := sub_pos.mpr (lt_of_le_of_ne (hle.trans hp₂) h1)
    let r : ℝ := (p₂ - p₁) / (1 - p₁)
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hle) h1sub.le
    have hr1 : r ≤ 1 := (div_le_one h1sub).mpr (by linarith)
    have hp_eq : 1 - (1 - p₁) * (1 - r) = p₂ := by
      simp only [r]
      field_simp [h1sub.ne']
      ring
    rw [pBiasedMeasure_eq_sum_ite, pBiasedMeasure_eq_sum_ite, ← hp_eq,
      ← sum_pWeight_mul_pWeight_union p₁ r]
    refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_
      (pWeight_nonneg hp₁ (hle.trans hp₂) W)
    by_cases hW : W ∈ upperClosure H
    · conv_lhs => rw [ite_eq_left hW, ← sum_pWeight (X := X) r]
      refine Finset.sum_le_sum fun U _ => ?_
      have hWU : W ∪ U ∈ upperClosure H := by
        obtain ⟨S, hS, hSW⟩ := (Finset.mem_filter.mp hW).right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hS, hSW.trans Finset.subset_union_left⟩
      rw [ite_eq_left hWU, mul_one]
    · rw [ite_eq_right hW]
      exact Finset.sum_nonneg fun U _ =>
        mul_nonneg (pWeight_nonneg hr0 hr1 U) (by split_ifs <;> norm_num)

end PBiasedBasics

/-! ### Section 2: Real-valued `C = 10` threshold corollaries via rational approximation -/

section RealThresholds

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem one_sub_mul_mul_one_add_pow_le {η : ℝ} (hη0 : 0 ≤ η) :
    ∀ ℓ : ℕ, (ℓ : ℝ) * η ≤ 1 → (1 - (ℓ : ℝ) * η) * (1 + η) ^ ℓ ≤ 1
  | 0, _ => by simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one, le_refl]
  | ℓ + 1, hle => by
    have hle' : (ℓ : ℝ) * η ≤ 1 := by push_cast at hle; linarith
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

/-- **Single-pass `C = 10` real cover-cost threshold theorem** (after [ParkPham2024, Theorem 1.1
and Lemma 2.1], lifted from `Cslib.SetFamily.rat_coverCost_sub_le_ratBernProb`): for every
`ℓ`-bounded family `H : Finset (Finset X)`, every `0 ≤ q`, and every cover-cost lower bound `c`,
`c - 21 / 50 ≤ pBiasedMeasure (min 1 (10 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`. -/
theorem coverCost_sub_le_pBiasedMeasure {ℓ : ℕ} {H : Finset (Finset X)}
    (hHℓ : ∀ S ∈ H, S.card ≤ ℓ) {q c : ℝ} (hq0 : 0 ≤ q)
    (hc : ∀ G, IsCover G H → c ≤ coverCost q G) :
    c - 21 / 50 ≤
      pBiasedMeasure (min 1 (10 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) * q)) (upperClosure H) := by
  set pStar : ℝ := min 1 (10 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) * q)
  have hpStar0 : 0 ≤ pStar := le_min zero_le_one (by positivity)
  have hpStar1 : pStar ≤ 1 := min_le_left _ _
  have hmeas_nn : 0 ≤ pBiasedMeasure pStar (upperClosure H) :=
    Finset.sum_nonneg fun A _ => pWeight_nonneg hpStar0 hpStar1 A
  by_cases hc_low : c ≤ 21 / 50
  · linarith
  · have hc_gt : 21 / 50 < c := lt_of_not_ge hc_low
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
      have huniv : upperClosure H = Finset.univ := by
        ext A
        simp only [upperClosure, mem_filter, mem_univ, true_and, iff_true]
        exact ⟨S, hS, hS0 ▸ empty_subset A⟩
      have hc1 : c ≤ 1 := by
        have := hc {∅} (fun _ _ => ⟨∅, mem_singleton_self _, empty_subset _⟩)
        simpa only [coverCost, sum_singleton, card_empty, pow_zero] using this
      rw [huniv, pBiasedMeasure_univ]
      linarith
    · rcases eq_or_lt_of_le hq0 with rfl | hqpos
      · have hempH : (∅ : Finset X) ∈ H := by
          by_contra h0
          have hcost0 : coverCost 0 H = 0 := by
            refine Finset.sum_eq_zero fun S hS => ?_
            have hne : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp
              fun h => h0 (h ▸ hS))
            exact zero_pow hne
          have := (hc H fun S hS => ⟨S, hS, Subset.rfl⟩).trans_eq hcost0
          linarith
        have huniv : upperClosure H = Finset.univ := by
          ext A
          simp only [upperClosure, mem_filter, mem_univ, true_and, iff_true]
          exact ⟨∅, hempH, empty_subset A⟩
        have hc1 : c ≤ 1 := by
          have := hc {∅} (fun _ _ => ⟨∅, mem_singleton_self _, empty_subset _⟩)
          simpa only [coverCost, sum_singleton, card_empty, pow_zero] using this
        rw [huniv, pBiasedMeasure_univ]
        linarith
      · by_contra hlt_meas
        have hlt' : pBiasedMeasure pStar (upperClosure H) < c - 21 / 50 := lt_of_not_ge hlt_meas
        set δ : ℝ := (c - 21 / 50 - pBiasedMeasure pStar (upperClosure H)) / 2
        have hδ : 0 < δ := by dsimp only [δ]; linarith
        have hbtwn_c : max (21 / 50 : ℝ) (c - δ) < c := max_lt hc_gt (by linarith)
        obtain ⟨c₁, hc₁_lo, hc₁_hi⟩ := exists_rat_btwn hbtwn_c
        have hc₁_gt_del : c - δ < (c₁ : ℝ) := (le_max_right _ _).trans_lt hc₁_lo
        have hc₁_pos : 0 < (c₁ : ℝ) := by
          have : (21 / 50 : ℝ) < (c₁ : ℝ) := (le_max_left _ _).trans_lt hc₁_lo
          linarith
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
        have hq₀_nn : 0 ≤ q₀ := Rat.cast_nonneg.mp hq₀_pos_r.le
        have hq_le_mul : q ≤ r₀ * (q₀ : ℝ) :=
          mul_comm (q₀ : ℝ) r₀ ▸ ((div_lt_iff₀ hr₀_pos).mp hq₀_lo).le
        have hcov_q₀ : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
            c₁ ≤ ∑ T ∈ G, q₀ ^ T.card := by
          intro G hG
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
                q ^ T.card ≤ (r₀ * (q₀ : ℝ)) ^ T.card := pow_le_pow_left₀ hq0 hq_le_mul T.card
                _ = r₀ ^ T.card * (q₀ : ℝ) ^ T.card := mul_pow _ _ _
                _ ≤ r₀ ^ ℓ * (q₀ : ℝ) ^ T.card :=
                    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr₀_gt1.le hTℓ) (by positivity)
            have h2 : coverCost (q₀ : ℝ) G' ≤ coverCost (q₀ : ℝ) G :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ G) fun _ _ _ => by positivity
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          have hmul_le : r₀ ^ ℓ * (c₁ : ℝ) ≤ r₀ ^ ℓ * coverCost (q₀ : ℝ) G := by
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
          refine min_le_min_left 1 ?_
          exact mul_le_mul_of_nonneg_left hq₀_hi.le (by positivity)
        have hrat_r : (c₁ : ℝ) - 21 / 50 ≤ pBiasedMeasure (p₀ : ℝ) (upperClosure H) := by
          rw [pBiasedMeasure_ratCast]
          have h1 : (((c₁ - 21 / 50 : ℚ) : ℝ)) ≤
              (Cslib.SetFamily.ratBernProb p₀ (upperClosure H) : ℝ) := Rat.cast_le.mpr hrat
          push_cast at h1
          exact h1
        have hmono := pBiasedMeasure_upperClosure_mono H hp₀0 hp₀_le_star hpStar1
        dsimp only [δ] at hc₁_gt_del hδ
        linarith

/-- **The Kahn–Kalai conjecture (`C = 20`)** ([KahnKalai2007, Conjecture 1]; after
[ParkPham2024, Theorem 1.1]): for every `ℓ`-bounded family `H : Finset (Finset X)` and every
`0 ≤ q`, if `H` is not `q`-small (`¬ IsSmall q H`), then
`1 / 2 < pBiasedMeasure (min 1 (20 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`. -/
theorem kahnKalai_threshold_le {ℓ : ℕ} {H : Finset (Finset X)}
    (hHℓ : ∀ S ∈ H, S.card ≤ ℓ) {q : ℝ} (hq0 : 0 ≤ q) (hnot : ¬ IsSmall q H) :
    1 / 2 < pBiasedMeasure (min 1 (20 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) * q)) (upperClosure H) := by
  have hcov2 : ∀ G, IsCover G H → (1 : ℝ) ≤ coverCost (2 * q) G := by
    intro G hG
    by_cases hemp : (∅ : Finset X) ∈ G
    · have h1 : (1 : ℝ) ≤ (2 * q) ^ (∅ : Finset X).card := by
        simp only [card_empty, pow_zero, le_refl]
      exact h1.trans (single_le_sum (f := fun T : Finset X => (2 * q) ^ T.card)
        (fun T _ => pow_nonneg (by linarith) _) hemp)
    · have hgt : (1 / 2 : ℝ) < coverCost q G := by
        by_contra hle
        exact hnot ⟨G, hG, le_of_not_gt hle⟩
      have h2le : 2 * coverCost q G ≤ coverCost (2 * q) G := by
        unfold coverCost
        rw [mul_sum]
        refine sum_le_sum fun T hT => ?_
        have hTne : T ≠ ∅ := fun h => hemp (h ▸ hT)
        have hTpos : 1 ≤ T.card := card_pos.2 (ne_empty_iff_nonempty.1 hTne)
        have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ T.card := by
          simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hTpos
        calc
          2 * q ^ T.card ≤ (2 : ℝ) ^ T.card * q ^ T.card :=
            mul_le_mul_of_nonneg_right h2pow (pow_nonneg hq0 _)
          _ = (2 * q) ^ T.card := (mul_pow 2 q T.card).symm
      linarith
  have hmain := coverCost_sub_le_pBiasedMeasure hHℓ (by linarith : 0 ≤ 2 * q) hcov2
  have hpeq : 10 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) * (2 * q) =
      20 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) * q := by ring
  rw [hpeq] at hmain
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
`29 / 50 ≤ pBiasedMeasure (min 1 (10 * (Nat.log 2 ℓ + 1) * q)) (upperClosure H)`. -/
theorem spread_threshold_ge {ℓ : ℕ} {H : Finset (Finset X)} (hHℓ : ∀ S ∈ H, S.card ≤ ℓ)
    {q : ℝ} (hq0 : 0 ≤ q) (hsp : IsFractionalSpread q H) :
    29 / 50 ≤ pBiasedMeasure (min 1 (10 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) * q)) (upperClosure H) := by
  have hmain := coverCost_sub_le_pBiasedMeasure hHℓ hq0
    (fun G hG => one_le_coverCost_of_isFractionalSpread hsp hG)
  linarith

private theorem one_sub_pow_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m : ℕ, 1 - (1 - p) ^ m ≤ (m : ℝ) * p
  | 0 => by simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul, le_refl]
  | m + 1 => by
    have ih := one_sub_pow_le_mul hp0 hp1 m
    have hpow_le : (1 - p) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ, Nat.cast_succ]
    nlinarith

private theorem one_sub_pBiasedMeasure_upperClosure (H : Finset (Finset X)) (p : ℝ) :
    1 - pBiasedMeasure p (upperClosure H) =
      ∑ A : Finset X, pWeight p A * if A ∉ upperClosure H then (1 : ℝ) else 0 := by
  have h1 :
      pBiasedMeasure p (upperClosure H) +
        ∑ A : Finset X, pWeight p A * (if A ∉ upperClosure H then (1 : ℝ) else 0) =
        ∑ A : Finset X, pWeight p A := by
    rw [pBiasedMeasure_eq_sum_ite, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hA : A ∈ upperClosure H
    · simp only [hA, not_true_eq_false, ↓reduceIte, mul_one, mul_zero, add_zero]
    · simp only [hA, not_false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add]
  rw [sum_pWeight] at h1
  linarith

private theorem miss_upperClosure_union_le (H : Finset (Finset X)) {p₁ p₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    1 - pBiasedMeasure (1 - (1 - p₁) * (1 - p₂)) (upperClosure H) ≤
      (1 - pBiasedMeasure p₁ (upperClosure H)) * (1 - pBiasedMeasure p₂ (upperClosure H)) := by
  rw [one_sub_pBiasedMeasure_upperClosure, ← sum_pWeight_mul_pWeight_union p₁ p₂]
  calc ∑ W : Finset X, pWeight p₁ W *
          ∑ U : Finset X, pWeight p₂ U * (if W ∪ U ∉ upperClosure H then (1 : ℝ) else 0)
      ≤ ∑ W : Finset X, pWeight p₁ W *
          ∑ U : Finset X, pWeight p₂ U *
            ((if W ∉ upperClosure H then (1 : ℝ) else 0) *
              (if U ∉ upperClosure H then (1 : ℝ) else 0)) := by
        refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_left ?_
            (pWeight_nonneg hp₂0 hp₂1 U)) (pWeight_nonneg hp₁0 hp₁1 W)
        by_cases hWU : W ∪ U ∉ upperClosure H
        · have hW : W ∉ upperClosure H := fun h => by
            obtain ⟨S, hS, hSW⟩ := (Finset.mem_filter.mp h).right
            exact hWU (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, S, hS, hSW.trans Finset.subset_union_left⟩)
          have hU : U ∉ upperClosure H := fun h => by
            obtain ⟨S, hS, hSU⟩ := (Finset.mem_filter.mp h).right
            exact hWU (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, S, hS, hSU.trans Finset.subset_union_right⟩)
          simp only [hWU, hW, hU, not_false_eq_true, ↓reduceIte, mul_one, le_refl]
        · rw [ite_eq_right hWU]
          split_ifs <;> norm_num
    _ = (1 - pBiasedMeasure p₁ (upperClosure H)) * (1 - pBiasedMeasure p₂ (upperClosure H)) := by
        rw [one_sub_pBiasedMeasure_upperClosure, one_sub_pBiasedMeasure_upperClosure,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ => by ring

private theorem miss_upperClosure_iter_le (H : Finset (Finset X)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ k : ℕ,
      1 - pBiasedMeasure (1 - (1 - p) ^ k) (upperClosure H) ≤
        (1 - pBiasedMeasure p (upperClosure H)) ^ k
  | 0 => by
    have hnn : 0 ≤ pBiasedMeasure 0 (upperClosure H) :=
      Finset.sum_nonneg fun A _ => pWeight_nonneg le_rfl (by norm_num) A
    simp only [pow_zero, sub_self]
    linarith
  | k + 1 => by
    have hmiss_nn : 0 ≤ 1 - pBiasedMeasure p (upperClosure H) :=
      sub_nonneg.mpr (pBiasedMeasure_le_one hp0 hp1 _)
    have hpk0 : 0 ≤ 1 - (1 - p) ^ k :=
      sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
    have hpk1 : 1 - (1 - p) ^ k ≤ 1 := sub_le_self _ (pow_nonneg (by linarith) _)
    have hcomb : 1 - (1 - p) * (1 - (1 - (1 - p) ^ k)) = 1 - (1 - p) ^ (k + 1) := by
      rw [pow_succ']
      ring
    calc 1 - pBiasedMeasure (1 - (1 - p) ^ (k + 1)) (upperClosure H)
        = 1 - pBiasedMeasure (1 - (1 - p) * (1 - (1 - (1 - p) ^ k))) (upperClosure H) := by
          rw [hcomb]
      _ ≤ (1 - pBiasedMeasure p (upperClosure H)) *
            (1 - pBiasedMeasure (1 - (1 - p) ^ k) (upperClosure H)) :=
          miss_upperClosure_union_le H hp0 hp1 hpk0 hpk1
      _ ≤ (1 - pBiasedMeasure p (upperClosure H)) *
            (1 - pBiasedMeasure p (upperClosure H)) ^ k :=
          mul_le_mul_of_nonneg_left (miss_upperClosure_iter_le H hp0 hp1 k) hmiss_nn
      _ = (1 - pBiasedMeasure p (upperClosure H)) ^ (k + 1) := by rw [pow_succ']

/-- **Iterated-layer `(α, (21 / 50) ^ ℓ)`-robust threshold bound (`C = 10`):** for any `1 ≤ ℓ`,
`α ∈ (0, 1]`, and nonempty `w`-bounded family `H : Finset (Finset X)` that is
`(10 * ℓ * (Nat.log 2 w + 1) / α)`-spread, a `p`-biased random subset at density `α` contains a
member of `H` with probability at least `1 - (21 / 50) ^ ℓ` (after
[AlweissLovettWuZhang2021, Theorem 1.9] and [FrankstonKahnNarayananPark2021, Theorem 1.6] via
[ParkPham2024, Theorems 1.1–1.2]). -/
theorem pBiasedMeasure_upperClosure_ge_of_iterated_spread {w ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {H : Finset (Finset X)} (hHne : H.Nonempty) (hHw : ∀ S ∈ H, S.card ≤ w)
    (hspread : Cslib.IsSpread (10 * (ℓ : ℝ) * ((Nat.log 2 w + 1 : ℕ) : ℝ) / α) H) :
    1 - (21 / 50 : ℝ) ^ ℓ ≤ pBiasedMeasure α (upperClosure H) := by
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
  have hhit1 : (29 / 50 : ℝ) ≤ pBiasedMeasure p₁ (upperClosure H) := by
    have hst := spread_threshold_ge hHw (inv_nonneg.mpr hκ_pos.le) hfrac
    rw [hp_eq, min_eq_right hp₁1] at hst
    exact hst
  have hmiss1 : 1 - pBiasedMeasure p₁ (upperClosure H) ≤ 21 / 50 := by linarith
  have hmiss1_nn : 0 ≤ 1 - pBiasedMeasure p₁ (upperClosure H) :=
    sub_nonneg.mpr (pBiasedMeasure_le_one hp₁0 hp₁1 _)
  have hiter := miss_upperClosure_iter_le H hp₁0 hp₁1 ℓ
  have hpow_le : (1 - pBiasedMeasure p₁ (upperClosure H)) ^ ℓ ≤ (21 / 50 : ℝ) ^ ℓ :=
    pow_le_pow_left₀ hmiss1_nn hmiss1 ℓ
  set pL : ℝ := 1 - (1 - p₁) ^ ℓ
  have hpL0 : 0 ≤ pL := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  have hpL_le_α : pL ≤ α := by
    have hber := one_sub_pow_le_mul hp₁0 hp₁1 ℓ
    have hmul : (ℓ : ℝ) * p₁ = α := by
      simp only [p₁]
      field_simp [hℓ_pos.ne']
    linarith
  have hmono := pBiasedMeasure_upperClosure_mono H hpL0 hpL_le_α hα1
  linarith

end RealThresholds

end Cslib.Threshold
