/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Foundations/Data/BitString.lean`)

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Signs of sums of bits and sign correlations

In the two-element Boolean ring, where `a + b = (a ^^ b)`, the sign of a sum of bits is the product
of their signs (`BitString.signVal_sum`), and the value of a product of bits is the product of
their values (`BitString.bitVal_prod`).

The **sign correlation** `∑ x, signVal (f x) * signVal (g x)` of two words `f g : X → Bool` counts
the positions where they agree minus those where they differ. It is
`2 #{x | f x = g x} - |X|` (`BitString.sum_signVal_mul_signVal_eq_two_mul_card_sub`) and
`|X| - 2 d(f, g)` for the Hamming distance `d` (`BitString.sum_signVal_mul_signVal_eq_card_sub`)
[O'Donnell, Section 1.4][ODonnell2014]. So `f` agrees with `g` on at least a `1 / 2 + ε` fraction
of the positions exactly when their correlation is at least `2 ε |X|`. Its exact integer counterpart
is `BitString.signInner`.

## Main definitions

* `Cslib.BitString.signInner`: integer `±1` inner product of two words `f g : X → Bool`.

## Main results

* `Cslib.BitString.signVal_sum`: the sign of a sum of bits is the product of their signs.
* `Cslib.BitString.bitVal_prod`: the value of a product of bits is the product of their values.
* `Cslib.BitString.bitVal_decide_exists_mem`: a finite OR is the complement of the product of
  the complemented indicators.
* `Cslib.BitString.sum_signVal_mul_signVal_eq_two_mul_card_sub`,
  `Cslib.BitString.sum_signVal_mul_signVal_eq_card_sub`: the sign correlation of two words by
  agreements and by Hamming distance.
* `Cslib.BitString.signInner_cast_eq_sum_signVal`,
  `Cslib.BitString.signInner_eq_card_sub_two_mul_hammingDist`, `Cslib.BitString.signInner_comm`,
  `Cslib.BitString.signInner_not_left`: real cast, Hamming distance identity, symmetry, and
  negation of `signInner`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset

/-- The indicator that some `a ∈ s` satisfies `p` is one minus the product of the indicators
of failure. -/
theorem bitVal_decide_exists_mem {α R : Type*} [CommRing R] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    bitVal R (decide (∃ a ∈ s, p a)) = 1 - ∏ a ∈ s, (1 - bitVal R (decide (p a))) := by
  simp only [← bitVal_not]
  simp only [bitVal, Bool.not_eq_true', decide_eq_false_iff_not, Finset.prod_boole,
    decide_eq_true_eq]
  simp only [← not_and, ← not_exists, ite_not]
  split <;> simp

/-- The sign of a sum in the two-element Boolean ring is the product of the signs. -/
theorem signVal_sum {α : Type*} (s : Finset α) (f : α → Bool) :
    signVal (∑ a ∈ s, f a) = ∏ a ∈ s, signVal (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty]; rfl
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, Bool.add_eq_xor, signVal_xor, ih]

/-- Reading a product of bits in a commutative monoid with zero preserves the product. -/
theorem bitVal_prod {α R : Type*} [CommMonoidWithZero R] (s : Finset α) (f : α → Bool) :
    bitVal R (∏ a ∈ s, f a) = ∏ a ∈ s, bitVal R (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; rfl
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ← ih, Bool.mul_eq_and]
    cases f a <;> simp

variable {X : Type*} [Fintype X]

/-- **Correlation counts agreements**: the sign correlation of two words is twice the number of
positions where they agree, minus the number of positions. -/
theorem sum_signVal_mul_signVal_eq_two_mul_card_sub (f g : X → Bool) :
    ∑ x, signVal (f x) * signVal (g x) = 2 * #{x | f x = g x} - Fintype.card X := by
  have h (x : X) : signVal (f x) * signVal (g x) = 2 * (if f x = g x then 1 else 0) - 1 := by
    rw [signVal_mul_signVal]
    split_ifs <;> norm_num
  simp only [h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul,
    mul_one]

/-- **Correlation is the length minus twice the distance**: the sign correlation of two words is
the number of positions minus twice their Hamming distance. -/
theorem sum_signVal_mul_signVal_eq_card_sub (f g : X → Bool) :
    ∑ x, signVal (f x) * signVal (g x) = Fintype.card X - 2 * hammingDist f g := by
  rw [sum_signVal_mul_signVal_eq_two_mul_card_sub, ← card_filter_eq_add_hammingDist f g]
  push_cast
  ring

/-- The integer `±1` inner product `∑ x, (if f x then 1 else -1) * (if g x then 1 else -1)` of two
Boolean words `f g : X → Bool`. -/
@[expose] def signInner (f g : X → Bool) : ℤ :=
  ∑ x, (if f x then (1 : ℤ) else -1) * (if g x then 1 else -1)

/-- Casting `signInner` to `ℝ` equals the real sign correlation `∑ x, signVal (f x) * signVal (g x)`
(the two sign flips cancel pairwise). -/
theorem signInner_cast_eq_sum_signVal (f g : X → Bool) :
    (signInner f g : ℝ) = ∑ x, signVal (f x) * signVal (g x) := by
  unfold signInner
  push_cast
  refine sum_congr rfl fun x _ => ?_
  cases f x <;> cases g x <;> simp

/-- Exact integer identity relating `signInner` and `hammingDist`:
`signInner f g = |X| - 2 * hammingDist f g`. -/
theorem signInner_eq_card_sub_two_mul_hammingDist (f g : X → Bool) :
    signInner f g = Fintype.card X - 2 * hammingDist f g := by
  have h : (signInner f g : ℝ) = Fintype.card X - 2 * hammingDist f g :=
    (signInner_cast_eq_sum_signVal f g).trans (sum_signVal_mul_signVal_eq_card_sub f g)
  exact_mod_cast h

/-- Symmetry of the integer `±1` inner product. -/
theorem signInner_comm (f g : X → Bool) : signInner f g = signInner g f := by
  unfold signInner
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Bitwise negation negates the integer `±1` inner product. -/
theorem signInner_not_left (f g : X → Bool) :
    signInner (fun x => !f x) g = -signInner f g := by
  unfold signInner
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases hf : f x <;> cases g x <;> simp [hf]

end Cslib.BitString
