/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, additive monoid algebras)

public import CslibFrontier.Init
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weighted coefficient sums of additive monoid algebras

A finitely supported function on an additive monoid carries the usual convolution product.
If a coefficient weight is subadditive, its sum over the support is subadditive. If the weight
is also submultiplicative, the support sum is submultiplicative under convolution. Polynomial
and multivariate-polynomial coefficient norms are instances of these two facts.

## Main results

* `Cslib.ForMathlib.AddMonoidAlgebra.sum_add_le_of_subadditive`: weighted support sums are
  subadditive.
* `Cslib.ForMathlib.AddMonoidAlgebra.sum_mul_le_of_submultiplicative`: weighted support sums
  are submultiplicative under convolution.
-/

public section

open Finset

namespace Cslib.ForMathlib.AddMonoidAlgebra

variable {M R S : Type*} [AddMonoid M] [Semiring R]

/-- The weighted support sum of a subadditive coefficient weight is subadditive. -/
theorem sum_add_le_of_subadditive [AddCommMonoid S] [PartialOrder S] [IsOrderedAddMonoid S]
    {ν : R → S} (h0 : ν 0 = 0) (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (p q : AddMonoidAlgebra R M) :
    ((p + q).sum fun _ a => ν a) ≤
      (p.sum fun _ a => ν a) + q.sum fun _ a => ν a := by
  classical
  have hs (r : AddMonoidAlgebra R M) (s : Finset M) (h : r.support ⊆ s) :
      (r.sum fun _ a => ν a) = ∑ i ∈ s, ν (r i) :=
    Finsupp.sum_of_support_subset r h (fun _ a => ν a) (fun _ _ => h0)
  let s := p.support ∪ q.support
  rw [hs (p + q) s Finsupp.support_add, hs p s subset_union_left,
    hs q s subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    simpa only [add_apply] using hadd (p i) (q i)

/-- The weighted support sum of a subadditive, submultiplicative coefficient weight is
submultiplicative under convolution. -/
theorem sum_mul_le_of_submultiplicative [CommSemiring S] [PartialOrder S] [IsOrderedRing S]
    {ν : R → S} (h0 : ν 0 = 0) (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hmul : ∀ a b, ν (a * b) ≤ ν a * ν b) (p q : AddMonoidAlgebra R M) :
    ((p * q).sum fun _ a => ν a) ≤
      (p.sum fun _ a => ν a) * q.sum fun _ a => ν a := by
  classical
  let N : AddMonoidAlgebra R M → S := fun r => r.sum fun _ a => ν a
  have hN0 : N 0 = 0 := by simp [N]
  have hNadd : ∀ r s, N (r + s) ≤ N r + N s := sum_add_le_of_subadditive h0 hadd
  have hp : ∑ i ∈ p.support, Finsupp.single i (p i) = p := Finsupp.sum_single p
  have hq : ∑ i ∈ q.support, Finsupp.single i (q i) = q := Finsupp.sum_single q
  change N (p * q) ≤ N p * N q
  conv_lhs => rw [← hp, ← hq]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
  calc
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support,
        N (Finsupp.single (i + j) (p i * q j)) :=
      (le_sum_of_subadditive N hN0.le hNadd _ _).trans
        (sum_le_sum fun i _ => le_sum_of_subadditive N hN0.le hNadd _ _)
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, ν (p i) * ν (q j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        (Finsupp.sum_single_index (h := fun _ a => ν a) h0).trans_le (hmul _ _)
    _ = N p * N q := (sum_mul_sum _ _ _ _).symm

end Cslib.ForMathlib.AddMonoidAlgebra
