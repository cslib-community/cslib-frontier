/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared internal helpers for slice-rank cap-set and sunflower bounds

Privately imported subset-count, binomial-cube, and coordinate-concatenation helpers reused across
the submodules of
`CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.SliceRankMethod.Internal

open Finset
open scoped BigOperators

/-- The number of subsets of `Fin n` of cardinality at most `d` equals `∑_{j ≤ d} C(n, j)`. -/
theorem card_powerset_le_eq_sum_choose (n d : ℕ) :
    #(univ.filter fun J : Finset (Fin n) => #J ≤ d) = ∑ j ∈ range (d + 1), n.choose j := by
  have hmaps : ∀ J ∈ univ.filter (fun J : Finset (Fin n) => #J ≤ d), #J ∈ range (d + 1) :=
    fun _ hJ => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hJ).2)
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun j hj => ?_
  have hfilter : (univ.filter fun J : Finset (Fin n) => #J ≤ d).filter (fun J => #J = j) =
      powersetCard j (univ : Finset (Fin n)) := by
    ext J
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    have hjd : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hjd, h⟩⟩
  rw [hfilter, card_powersetCard, card_univ, Fintype.card_fin]

/-- Pure-`ℕ` cubic binomial bound `4 ^ n * (∑_{j ≤ n/3} C(n, j)) ^ 3 ≤ 27 ^ n`, derived from the
weighted Hamming-ball estimate `Cslib.sum_range_choose_mul_pow_le`. -/
theorem four_pow_mul_sum_choose_cube_le (n : ℕ) :
    4 ^ n * (∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 ≤ 27 ^ n := by
  have hball := Cslib.sum_range_choose_mul_pow_le 2 n (n / 3) (by decide)
  have hcube : (∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 * (2 ^ n) ^ 3 ≤
      (2 ^ (n / 3)) ^ 3 * (3 ^ n) ^ 3 := by
    simpa only [mul_pow] using Nat.pow_le_pow_left hball 3
  have hdiv : (2 ^ (n / 3)) ^ 3 ≤ 2 ^ n := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ n)
  calc 2 ^ n * (4 ^ n * (∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3)
      = (∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 * (2 ^ n) ^ 3 := by
          rw [pow_right_comm 2 n 3, show (2 ^ 3 : ℕ) = 2 * 4 by decide, mul_pow]
          ring
    _ ≤ (2 ^ (n / 3)) ^ 3 * (3 ^ n) ^ 3 := hcube
    _ ≤ 2 ^ n * 27 ^ n := by
          rw [pow_right_comm 3 n 3, show (3 ^ 3 : ℕ) = 27 by decide]
          exact Nat.mul_le_mul_right _ hdiv

/-- `Fin.append` is injective on pairs of tuples. -/
theorem finAppend_inj {α : Type*} {n₁ n₂ : ℕ} {u₁ u₂ : Fin n₁ → α} {v₁ v₂ : Fin n₂ → α}
    (h : Fin.append u₁ v₁ = Fin.append u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨funext fun j => by simpa only [Fin.append_left] using congr_fun h (Fin.castAdd n₂ j),
   funext fun j => by simpa only [Fin.append_right] using congr_fun h (Fin.natAdd n₁ j)⟩

/-- `Fin.append` preserves pointwise addition. -/
@[scoped grind =]
theorem finAppend_add {R : Type*} [Add R] {n₁ n₂ : ℕ}
    (u₁ u₂ : Fin n₁ → R) (v₁ v₂ : Fin n₂ → R) :
    Fin.append (u₁ + u₂) (v₁ + v₂) = Fin.append u₁ v₁ + Fin.append u₂ v₂ :=
  funext (Fin.addCases (fun _ => by simp only [Fin.append_left, Pi.add_apply])
    (fun _ => by simp only [Fin.append_right, Pi.add_apply]))

/-- `Fin.append` preserves `ℕ`-scalar multiplication. -/
@[scoped grind =]
theorem finAppend_nsmul {R : Type*} [AddMonoid R] {n₁ n₂ : ℕ} (c : ℕ)
    (u : Fin n₁ → R) (v : Fin n₂ → R) :
    Fin.append (c • u) (c • v) = c • Fin.append u v :=
  funext (Fin.addCases (fun _ => by simp only [Fin.append_left, Pi.smul_apply])
    (fun _ => by simp only [Fin.append_right, Pi.smul_apply]))

/-- Coordinate-concatenation product of two finite sets of `Fin`-indexed tuples. -/
@[expose] def prodConcatFinset {R : Type*} [DecidableEq R] {n₁ n₂ : ℕ}
    (A : Finset (Fin n₁ → R)) (B : Finset (Fin n₂ → R)) : Finset (Fin (n₁ + n₂) → R) :=
  (A ×ˢ B).image fun q => Fin.append q.1 q.2

/-- Coordinate-concatenation multiplies cardinalities. -/
@[simp, scoped grind =]
theorem card_prodConcatFinset {R : Type*} [DecidableEq R] {n₁ n₂ : ℕ}
    (A : Finset (Fin n₁ → R)) (B : Finset (Fin n₂ → R)) :
    #(prodConcatFinset A B) = #A * #B := by
  have hf_inj : Function.Injective
      (fun q : (Fin n₁ → R) × (Fin n₂ → R) => Fin.append q.1 q.2) :=
    fun _ _ hEq => Prod.ext (finAppend_inj hEq).1 (finAppend_inj hEq).2
  rw [prodConcatFinset, card_image_of_injective _ hf_inj, card_product]

/-- Decomposing a `3`-AP relation `x + y = 2 • z` in `prodConcatFinset A B` into left and right
factor `3`-AP relations. -/
theorem prodConcatFinset_threeAP_decomp {R : Type*} [DecidableEq R] [AddMonoid R]
    {n₁ n₂ : ℕ} {A : Finset (Fin n₁ → R)} {B : Finset (Fin n₂ → R)}
    {x y z : Fin (n₁ + n₂) → R} (hx : x ∈ prodConcatFinset A B)
    (hy : y ∈ prodConcatFinset A B) (hz : z ∈ prodConcatFinset A B) (hsum : x + y = 2 • z) :
    ∃ qx qy qz : (Fin n₁ → R) × (Fin n₂ → R),
      qx.1 ∈ A ∧ qx.2 ∈ B ∧ qy.1 ∈ A ∧ qy.2 ∈ B ∧ qz.1 ∈ A ∧ qz.2 ∈ B ∧
        x = Fin.append qx.1 qx.2 ∧ y = Fin.append qy.1 qy.2 ∧ z = Fin.append qz.1 qz.2 ∧
        qx.1 + qy.1 = 2 • qz.1 ∧ qx.2 + qy.2 = 2 • qz.2 := by
  rcases mem_image.mp hx with ⟨qx, hqx, rfl⟩
  rcases mem_image.mp hy with ⟨qy, hqy, rfl⟩
  rcases mem_image.mp hz with ⟨qz, hqz, rfl⟩
  rw [← finAppend_add, ← finAppend_nsmul] at hsum
  obtain ⟨hsum₁, hsum₂⟩ := finAppend_inj hsum
  exact ⟨qx, qy, qz, (mem_product.mp hqx).1, (mem_product.mp hqx).2,
    (mem_product.mp hqy).1, (mem_product.mp hqy).2, (mem_product.mp hqz).1,
    (mem_product.mp hqz).2, rfl, rfl, rfl, hsum₁, hsum₂⟩

/-- Iterated coordinate-concatenation product `B^m ⊆ (Fin (d * m) → R)`. -/
@[expose] def prodConcatPow {R : Type*} [DecidableEq R] [Zero R] {d : ℕ}
    (B : Finset (Fin d → R)) : (m : ℕ) → Finset (Fin (d * m) → R)
  | 0 => {0}
  | m + 1 => prodConcatFinset (prodConcatPow B m) B

/-- Iterated coordinate-concatenation raises cardinality to the `m`-th power. -/
@[simp, scoped grind =]
theorem card_prodConcatPow {R : Type*} [DecidableEq R] [Zero R] {d : ℕ}
    (B : Finset (Fin d → R)) (m : ℕ) :
    #(prodConcatPow B m) = #B ^ m := by
  induction m with
  | zero => simp only [prodConcatPow, card_singleton, pow_zero]
  | succ m ih => rw [prodConcatPow, card_prodConcatFinset, ih, pow_succ]

/-- Any family predicate preserved by `{0}` and `prodConcatFinset` is preserved by
`prodConcatPow`. -/
theorem prodConcatPow_preserves {R : Type*} [DecidableEq R] [Zero R] {d : ℕ}
    (P : ∀ {n : ℕ}, Finset (Fin n → R) → Prop) {B : Finset (Fin d → R)}
    (h0 : P ({0} : Finset (Fin (d * 0) → R))) (hB : P B)
    (hstep : ∀ {n₁ n₂ : ℕ} {X : Finset (Fin n₁ → R)} {Y : Finset (Fin n₂ → R)},
      P X → P Y → P (prodConcatFinset X Y)) (m : ℕ) :
    P (prodConcatPow B m) := by
  induction m with
  | zero => exact h0
  | succ m ih => exact hstep ih hB

end Cslib.Combinatorics.SliceRankMethod.Internal
