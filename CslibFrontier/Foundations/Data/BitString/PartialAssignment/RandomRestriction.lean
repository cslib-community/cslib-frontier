/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Product `p`-random restrictions on partial assignments

This module defines the product `p`-random restriction distribution `R_p` on
`PartialAssignment (Fin n)`: each coordinate is independently left free (`none`) with probability
`p`, or fixed to `false` or `true` each with probability `(1 - p) / 2`.

## Main definitions

* `Cslib.BitString.rpCoordWeight`: single-coordinate weight under `R_p`.
* `Cslib.BitString.rpWeight`: product weight of a partial assignment `ρ`.
* `Cslib.BitString.rpProb`: total `R_p`-probability mass of a finite set of partial assignments.

## Main results

* `Cslib.BitString.rpCoordWeight_nonneg`, `Cslib.BitString.sum_rpCoordWeight`: nonnegativity and
  unit-sum normalization of single-coordinate weights.
* `Cslib.BitString.rpWeight_nonneg`, `Cslib.BitString.sum_rpWeight`: nonnegativity and unit-sum
  normalization of `rpWeight p` over `PartialAssignment (Fin n)`.
* `Cslib.BitString.rpProb_nonneg`, `Cslib.BitString.rpProb_mono`, `Cslib.BitString.rpProb_univ`:
  basic probability properties of `rpProb`.
* `Cslib.BitString.rpWeight_update_some`, `Cslib.BitString.rpWeight_eq_mul_update_some`: ratio
  identities for fixing a free coordinate.
* `Cslib.BitString.rpProb_all_free_eq_pow`: under `R_p`, the probability that every coordinate in
  `T` stays free equals `p ^ #T`.
-/

public section

namespace Cslib.BitString

open Finset Function

/-- Single-coordinate weight of the `p`-random restriction distribution `R_p`: `none` gets weight
`p` and each constant `some b` gets weight `(1 - p) / 2`. -/
@[expose] noncomputable def rpCoordWeight (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

/-- Product weight of a partial assignment `ρ` under `R_p`. -/
@[expose] noncomputable def rpWeight {n : ℕ} (p : ℝ) (ρ : PartialAssignment (Fin n)) : ℝ :=
  ∏ i : Fin n, rpCoordWeight p (ρ i)

/-- Total `R_p`-probability mass of a finite set `S` of partial assignments. -/
@[expose] noncomputable def rpProb {n : ℕ} (p : ℝ) (S : Finset (PartialAssignment (Fin n))) : ℝ :=
  ∑ ρ ∈ S, rpWeight p ρ

section Properties

variable {n : ℕ}

theorem rpCoordWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (o : Option Bool) :
    0 ≤ rpCoordWeight p o := by
  cases o <;> simp [rpCoordWeight] <;> linarith

/-- The single-coordinate weights `rpCoordWeight p` sum to `1` over `Option Bool`. -/
theorem sum_rpCoordWeight (p : ℝ) : ∑ o : Option Bool, rpCoordWeight p o = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  dsimp only [rpCoordWeight]
  ring

theorem rpWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : PartialAssignment (Fin n)) :
    0 ≤ rpWeight p ρ :=
  Finset.prod_nonneg fun i _ => rpCoordWeight_nonneg hp0 hp1 (ρ i)

theorem rpProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (PartialAssignment (Fin n))) :
    0 ≤ rpProb p S :=
  Finset.sum_nonneg fun ρ _ => rpWeight_nonneg hp0 hp1 ρ

theorem rpProb_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S T : Finset (PartialAssignment (Fin n))} (hST : S ⊆ T) :
    rpProb p S ≤ rpProb p T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun ρ _ _ => rpWeight_nonneg hp0 hp1 ρ

/-- The weights `rpWeight p ρ` sum to `1` over all partial assignments
`PartialAssignment (Fin n)`. -/
theorem sum_rpWeight (p : ℝ) :
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ = 1 := by
  calc ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ
      = ∑ ρ : Fin n → Option Bool, ∏ i : Fin n, rpCoordWeight p (ρ i) := rfl
    _ = ∏ i : Fin n, ∑ o : Option Bool, rpCoordWeight p o :=
        (Fintype.prod_sum (fun (_ : Fin n) (o : Option Bool) => rpCoordWeight p o)).symm
    _ = ∏ _ : Fin n, (1 : ℝ) := Finset.prod_congr rfl fun _ _ => sum_rpCoordWeight p
    _ = 1 := Finset.prod_const_one

theorem rpProb_univ (p : ℝ) :
    rpProb p (univ : Finset (PartialAssignment (Fin n))) = 1 :=
  sum_rpWeight p

/-- Fixing a free coordinate `i` of `ρ` to `b` multiplies `rpWeight p ρ` by `(1 - p) / (2 * p)`. -/
theorem rpWeight_update_some {p : ℝ} (hp0 : p ≠ 0) {ρ : PartialAssignment (Fin n)} {i : Fin n}
    (hi : ρ i = none) (b : Bool) :
    rpWeight p (update ρ i (some b)) = ((1 - p) / (2 * p)) * rpWeight p ρ := by
  unfold rpWeight
  rw [← Finset.mul_prod_erase univ _ (mem_univ i),
    ← Finset.mul_prod_erase univ (fun j => rpCoordWeight p (ρ j)) (mem_univ i)]
  have hrest :
      ∏ j ∈ univ.erase i, rpCoordWeight p (update ρ i (some b) j) =
        ∏ j ∈ univ.erase i, rpCoordWeight p (ρ j) :=
    Finset.prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  rw [hrest, update_self, hi]
  simp only [rpCoordWeight]
  field_simp

/-- Inverse ratio of `rpWeight_update_some`: when `ρ i = none` and `p ≠ 1`,
`rpWeight p ρ = (2 * p / (1 - p)) * rpWeight p (update ρ i (some b))`. -/
theorem rpWeight_eq_mul_update_some {p : ℝ} (hp1 : p ≠ 1)
    {ρ : PartialAssignment (Fin n)} {i : Fin n} (hi : ρ i = none) (b : Bool) :
    rpWeight p ρ = (2 * p / (1 - p)) * rpWeight p (update ρ i (some b)) := by
  unfold rpWeight
  rw [← Finset.mul_prod_erase univ _ (mem_univ i),
    ← Finset.mul_prod_erase univ (fun j => rpCoordWeight p (update ρ i (some b) j)) (mem_univ i)]
  have hrest :
      ∏ j ∈ univ.erase i, rpCoordWeight p (update ρ i (some b) j) =
        ∏ j ∈ univ.erase i, rpCoordWeight p (ρ j) :=
    Finset.prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  rw [hrest, update_self, hi]
  simp only [rpCoordWeight]
  field_simp

/-- Under `R_p`, the probability that every coordinate in `T` stays free (`none`) is `p ^ #T`. -/
theorem rpProb_all_free_eq_pow (p : ℝ) (T : Finset (Fin n)) :
    rpProb p (univ.filter fun ρ => ∀ i ∈ T, ρ i = none) = p ^ T.card := by
  classical
  let w : Fin n → Option Bool → ℝ := fun i o =>
    if i ∈ T then (if o = none then rpCoordWeight p o else 0) else rpCoordWeight p o
  have hprod : ∀ ρ : PartialAssignment (Fin n),
      (if ∀ i ∈ T, ρ i = none then rpWeight p ρ else 0) = ∏ i : Fin n, w i (ρ i) := fun ρ => by
    split_ifs with hfree
    · refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ T
      · simp [w, hi, hfree i hi]
      · simp [w, hi]
    · push Not at hfree
      obtain ⟨i, hiT, hine⟩ := hfree
      exact (Finset.prod_eq_zero (mem_univ i) (by simp [w, hiT, hine])).symm
  calc rpProb p (univ.filter fun ρ => ∀ i ∈ T, ρ i = none)
      = ∑ ρ : PartialAssignment (Fin n), if ∀ i ∈ T, ρ i = none then rpWeight p ρ else 0 := by
        rw [rpProb, Finset.sum_filter]
    _ = ∑ ρ : Fin n → Option Bool, ∏ i : Fin n, w i (ρ i) :=
        Finset.sum_congr rfl fun ρ _ => hprod ρ
    _ = ∏ i : Fin n, ∑ o : Option Bool, w i o := (Fintype.prod_sum w).symm
    _ = ∏ i : Fin n, (if i ∈ T then p else 1) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ T
        · simp [w, hi, rpCoordWeight]
        · simp only [w, hi, ↓reduceIte, sum_rpCoordWeight]
    _ = p ^ T.card := by simp

end Properties

end Cslib.BitString
