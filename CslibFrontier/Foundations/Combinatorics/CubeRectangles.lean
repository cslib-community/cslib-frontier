/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Counting monochromatic rectangles on pairs of Boolean words

Let a third Boolean word select a matrix whose rows and columns are also
Boolean words. Each entry may have many colors. Suppose a rectangle of
one color determines the third word, given the bits outside the coordinates
where both the rows and the columns differ. Cauchy–Schwarz counts such
rectangles from below and an encoding per coordinate counts them from
above. This bounds the average number of colors per entry as a fraction
of the total number of colors.

## Main results

* `cube_rectangle_multicount` bounds the total number of incidences.
-/

public section

namespace Cslib.BitString

open Finset

private theorem square_sum_bound {X : Type*} [Fintype X] (f : X → ℕ) :
    (∑ x, f x) ^ 2 ≤ Fintype.card X * ∑ x, f x ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℕ)) f

private theorem rectangle_bound {U X : Type*} [Fintype U] [Fintype X]
    (f : U → X → X → ℕ) :
    (∑ u, ∑ b, ∑ a, f u a b) ^ 4 ≤ Fintype.card U ^ 3 * Fintype.card X ^ 4 *
      ∑ u, ∑ a, ∑ a', ∑ b, ∑ b', (f u a b * f u a' b) * (f u a b' * f u a' b') := by
  let p (u : U) (a a' : X) (b : X) := f u a b * f u a' b
  have h (u : U) : ∑ b, (∑ a, f u a b) ^ 2 = ∑ a, ∑ a', ∑ b, p u a a' b := by
    simp only [sq, sum_mul_sum, p]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  have h₁ := square_sum_bound (fun z : U × X => ∑ a, f z.1 a z.2)
  simp only [Fintype.sum_prod_type, Fintype.card_prod, h] at h₁
  have h₂ := square_sum_bound (fun z : U × X × X => ∑ b, p z.1 z.2.1 z.2.2 b)
  simp only [Fintype.sum_prod_type, Fintype.card_prod] at h₂
  have he (u a a') : (∑ b, p u a a' b) ^ 2 = ∑ b, ∑ b', p u a a' b * p u a a' b' := by
    rw [sq, sum_mul_sum]
  simp only [he] at h₂
  rw [show 4 = 2 * 2 from rfl, pow_mul]
  refine (Nat.pow_le_pow_left h₁ 2).trans ?_
  rw [mul_pow]
  refine (Nat.mul_le_mul_left _ h₂).trans ?_
  rw [← mul_assoc]
  apply Nat.le_of_eq
  congr 1
  ring

private abbrev Seven := {q : Bool × Bool × Bool // q ≠ (true, true, true)}

private def encodeCorner (a a' b b' t : Bool) : Seven :=
  ⟨(a ^^ a', b ^^ b', if a = a' ∨ b = b' then t else false), by decide +revert⟩

private theorem decodeCorner (a a' b b' t c c' d d' s : Bool)
    (ha : a = c) (hb : b = d) (he : encodeCorner a a' b b' t = encodeCorner c c' d d' s) :
    a' = c' ∧ b' = d' ∧ (a = a' ∨ b = b' → t = s) := by
  subst c d
  simp only [encodeCorner, Subtype.mk.injEq, Prod.mk.injEq, Bool.xor_right_inj] at he
  obtain ⟨rfl, rfl, h⟩ := he
  exact ⟨rfl, rfl, fun hs => by simpa only [ite_eq_left hs] using h⟩

variable {J H : Type*} [Fintype J] [Fintype H]

private theorem count_color [DecidableEq J]
    (P : (J → Bool) → (J → Bool) → (J → Bool) → Prop) [∀ a b t, Decidable (P a b t)]
    (h : ∀ a a' b b' t t', P a b t → P a' b t → P a b' t → P a' b' t →
      P a b t' → P a' b t' → P a b' t' → P a' b' t' →
      (∀ j, a j = a' j ∨ b j = b' j → t j = t' j) → t = t') :
    (∑ t, ∑ a, ∑ a', ∑ b, ∑ b',
      ((if P a b t then 1 else 0) * (if P a' b t then 1 else 0)) *
        ((if P a b' t then 1 else 0) * (if P a' b' t then 1 else 0))) ≤
      28 ^ Fintype.card J := by
  let X := J → Bool
  let R : X × X × X × X × X → Prop :=
    fun ⟨t,a,a',b,b'⟩ => P a b t ∧ P a' b t ∧ P a b' t ∧ P a' b' t
  classical
  let enc : X × X × X × X × X → J → Bool × Bool × Seven :=
    fun ⟨t,a,a',b,b'⟩ j => (a j, b j, encodeCorner (a j) (a' j) (b j) (b' j) (t j))
  have hin : Set.InjOn enc ↑(univ.filter R) := by
    rintro ⟨t,a,a',b,b'⟩ hp ⟨s,c,c',d,d'⟩ hq he
    have heq (j) := congrFun he j
    simp only [enc, Prod.mk.injEq] at heq
    have hd (j) := decodeCorner _ _ _ _ _ _ _ _ _ _
      (heq j).1 (heq j).2.1 (heq j).2.2
    have hac : a = c := funext fun j => (heq j).1
    have hbd : b = d := funext fun j => (heq j).2.1
    have hac' : a' = c' := funext fun j => (hd j).1
    have hbd' : b' = d' := funext fun j => (hd j).2.1
    subst c d c' d'
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_filter.mp hp).2
    obtain ⟨h₅,h₆,h₇,h₈⟩ := (mem_filter.mp hq).2
    rw [h a a' b b' t s h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ (fun j => (hd j).2.2)]
  have hc := card_le_card_of_injOn enc (fun _ _ => mem_univ _) hin
  have h7 : Fintype.card Seven = 7 := by decide
  rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, h7, card_filter] at hc
  simpa only [R, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, ite_and,
    show 2 * (2 * 7) = 28 by decide] using hc

open scoped Classical in
/-- Suppose a monochromatic rectangle and the bits outside its simultaneous
differences determine the third word. The average fraction of available colors
per triple is exponentially small. The sum counts incidences with multiplicity. -/
theorem cube_rectangle_multicount
    (P : (J → Bool) → (J → Bool) → (J → Bool) → (H → Bool) → Prop)
    (h : ∀ a a' b b' t t' y, P a b t y → P a' b t y → P a b' t y →
      P a' b' t y → P a b t' y → P a' b t' y → P a b' t' y →
      P a' b' t' y → (∀ j, a j = a' j ∨ b j = b' j → t j = t' j) → t = t') :
    (∑ t, ∑ b, ∑ a, Nat.card {y // P a b t y}) ^ 4 ≤
      3584 ^ Fintype.card J * (2 ^ Fintype.card H) ^ 4 := by
  classical
  let X := J → Bool
  let Y := H → Bool
  let f (u : Y × X) (a b : X) : ℕ := if P a b u.2 u.1 then 1 else 0
  have hs : (∑ u, ∑ b, ∑ a, f u a b) = ∑ t, ∑ b, ∑ a, Nat.card {y // P a b t y} := by
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset Y)) (t := (univ : Finset X))]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, f]
    rfl
  have hu (y : Y) : (∑ t, ∑ a, ∑ a', ∑ b, ∑ b',
      (f (y, t) a b * f (y, t) a' b) * (f (y, t) a b' * f (y, t) a' b')) ≤
      28 ^ Fintype.card J :=
    count_color (fun a b t => P a b t y) (fun a a' b b' t t' => h a a' b b' t t' y)
  have hsum := sum_le_sum (s := univ) fun y _ => hu y
  rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at hsum
  have hb := rectangle_bound f
  rw [hs, Fintype.sum_prod_type, Fintype.card_prod] at hb
  refine hb.trans ((Nat.mul_le_mul_left _ hsum).trans (le_of_eq ?_))
  simp only [X, Y, Fintype.card_fun, Fintype.card_bool]
  rw [show 3584 = 2 ^ 7 * 28 by decide, mul_pow (2 ^ 7 : ℕ) 28,
    pow_right_comm (2 : ℕ) 7]
  ring

end Cslib.BitString
