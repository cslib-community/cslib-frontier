/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib `Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Magnitude bounds for finite sums and products

Pointwise magnitude inequalities for finite sums, support-bounded sums of products, unit-weighted
linear combinations, finite products, and mapped list sums over ordered rings.

## Main results

* `Finset.abs_sum_le_card_mul_of_abs_le`: if `|f i| ≤ A` on `s`, then `|∑ i ∈ s, f i| ≤ s.card * A`.
* `Finset.sum_mul_le_of_card_ne_zero_le`: if `A i ≤ CA`, `0 ≤ D i ≤ CD` on `s`, and at most `K`
  indices in `s` have `A i ≠ 0`, then `∑ i ∈ s, A i * D i ≤ K * CA * CD`.
* `Finset.abs_sum_mul_le_card_mul`: if `|c i| ≤ 1` and `|a i| ≤ A` on `s`, then
  `|∑ i ∈ s, c i * a i| ≤ s.card * A`.
* `Finset.abs_prod_le_one_of_abs_le_one`: if `|f i| ≤ 1` on `s`, then `|∏ i ∈ s, f i| ≤ 1`.
* `List.abs_sum_map_le_length`: if `|f a| ≤ 1` for every `a ∈ s`, then
  `|(s.map f).sum| ≤ s.length`.
-/

public section

open Finset

/-- The absolute value of a finite sum is at most the cardinality of the index set times any
uniform pointwise bound on the summands. -/
theorem Finset.abs_sum_le_card_mul_of_abs_le {ι R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] (s : Finset ι) {f : ι → R} {A : R} (h : ∀ i ∈ s, |f i| ≤ A) :
    |∑ i ∈ s, f i| ≤ s.card * A :=
  (Finset.abs_sum_le_sum_abs f s).trans <|
    (Finset.sum_le_card_nsmul s _ A h).trans_eq (nsmul_eq_mul _ _)

/-- A finite sum of products `A i * D i` with `A i ≤ CA`, `0 ≤ D i ≤ CD`, and at most `K`
nonzero values of `A` on `s` is bounded above by `K * CA * CD`. -/
theorem Finset.sum_mul_le_of_card_ne_zero_le {ι R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] [DecidableEq R] (s : Finset ι) {A D : ι → R} {CA CD : R} {K : ℕ}
    (hCA : 0 ≤ CA) (hCD : 0 ≤ CD) (hA : ∀ i ∈ s, A i ≤ CA) (hD0 : ∀ i ∈ s, 0 ≤ D i)
    (hD : ∀ i ∈ s, D i ≤ CD) (hK : #{i ∈ s | A i ≠ 0} ≤ K) :
    ∑ i ∈ s, A i * D i ≤ K * CA * CD :=
  calc ∑ i ∈ s, A i * D i
      = ∑ i ∈ s with A i ≠ 0, A i * D i :=
        (Finset.sum_filter_of_ne fun _ _ => left_ne_zero_of_mul).symm
    _ ≤ #{i ∈ s | A i ≠ 0} • (CA * CD) :=
        Finset.sum_le_card_nsmul _ _ _ fun i hi =>
          have hi' := (Finset.mem_filter.mp hi).1
          (mul_le_mul_of_nonneg_right (hA i hi') (hD0 i hi')).trans
            (mul_le_mul_of_nonneg_left (hD i hi') hCA)
    _ = (#{i ∈ s | A i ≠ 0} : R) * (CA * CD) := nsmul_eq_mul _ _
    _ ≤ (K : R) * (CA * CD) :=
        mul_le_mul_of_nonneg_right (Nat.mono_cast hK) (mul_nonneg hCA hCD)
    _ = K * CA * CD := (mul_assoc _ _ _).symm

/-- A finite linear combination whose weights have absolute value at most `1` and whose values
have absolute value at most `A` has absolute value at most `s.card * A`. -/
theorem Finset.abs_sum_mul_le_card_mul {ι R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] (s : Finset ι) {c a : ι → R} {A : R}
    (hc : ∀ i ∈ s, |c i| ≤ 1) (ha : ∀ i ∈ s, |a i| ≤ A) :
    |∑ i ∈ s, c i * a i| ≤ s.card * A :=
  Finset.abs_sum_le_card_mul_of_abs_le s fun i hi =>
    (abs_mul (c i) (a i)).trans_le <|
      (mul_le_of_le_one_left (abs_nonneg _) (hc i hi)).trans (ha i hi)

/-- A finite product of factors with absolute value at most `1` has absolute value at most `1`. -/
theorem Finset.abs_prod_le_one_of_abs_le_one {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] (s : Finset ι) {f : ι → R} (h : ∀ i ∈ s, |f i| ≤ 1) :
    |∏ i ∈ s, f i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h a (mem_insert_self a s))).trans
      (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Mapping a list through a function bounded in absolute value by `1` on its elements produces a
sum of absolute value at most the length of the list. -/
theorem List.abs_sum_map_le_length {α R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] {f : α → R} (s : List α) (hf : ∀ a ∈ s, |f a| ≤ 1) :
    |(s.map f).sum| ≤ s.length := by
  induction s with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc |f a + (t.map f).sum|
        ≤ |f a| + |(t.map f).sum| := abs_add_le _ _
      _ ≤ 1 + t.length := add_le_add (hf a List.mem_cons_self)
          (ih fun b hb => hf b (List.mem_cons_of_mem a hb))
      _ = t.length + 1 := add_comm _ _
