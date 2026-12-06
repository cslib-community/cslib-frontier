/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import Mathlib.Data.Finset.Preimage
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Subset Möbius transforms on disjoint coordinates

The row in Lemma D.2 of [OpenAI2026ETH] (p. 56) evaluates a product of factors on
(test, variable) pairs. Each factor reads only the fiber of its own test. The Möbius
coefficient of the product is therefore the product of the coefficients on these fibers.
-/

public section

namespace Finset

variable {ι κ : Type*}

/-- The second coordinates paired with `i` in a finite relation. -/
noncomputable abbrev prodFiber (S : Finset (ι × κ)) (i : ι) : Finset κ :=
  S.preimage (Prod.mk i) (Prod.mk_right_injective i).injOn

theorem prodFiber_insert [DecidableEq ι] [DecidableEq κ] (S : Finset (ι × κ)) (i j : ι) (x : κ) :
    (insert (i, x) S).prodFiber j =
      if j = i then insert x (S.prodFiber j) else S.prodFiber j := by
  ext y
  by_cases h : j = i <;> simp [prodFiber, h]

end Finset

namespace Cslib.BitString

open Finset

/-- Inserting a coordinate takes the finite difference of the function before transforming
on the remaining coordinates. -/
theorem subsetMobius_insert {ι M : Type*} [DecidableEq ι] [AddCommGroup M] (f : Finset ι → M)
    {x : ι} {S : Finset ι} (hx : x ∉ S) :
    subsetMobius f (insert x S) = subsetMobius (fun T => f (insert x T) - f T) S := by
  rw [subsetMobius, subsetMobius, sum_powerset_insert hx, ← sum_add_distrib,
    card_insert_of_notMem hx]
  apply sum_congr rfl
  intro T hT
  have hsub := mem_powerset.mp hT
  rw [card_insert_of_notMem (fun h => hx (hsub h)), Nat.succ_sub (card_le_card hsub),
    Nat.add_sub_add_right, pow_succ, mul_neg_one, neg_smul, smul_sub]
  abel

/-- The Möbius coefficient of a product of functions on disjoint fibers is the product
of the fiber coefficients. Every first coordinate in the chosen set must index a factor. -/
theorem subsetMobius_prod_fibers {ι κ R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → Finset κ → R) (S : Finset (ι × κ)) (hS : ∀ p ∈ S, p.1 ∈ s) :
    subsetMobius (fun T => ∏ i ∈ s, f i (T.prodFiber i)) S =
      ∏ i ∈ s, subsetMobius (f i) (S.prodFiber i) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp [subsetMobius, prodFiber]
  | insert p S hp ih =>
    obtain ⟨a, x⟩ := p
    have ha := hS (a, x) (mem_insert_self ..)
    have hx : x ∉ S.prodFiber a := fun h => hp (mem_preimage.mp h)
    let g (i : ι) (U : Finset κ) := if i = a then f i (insert x U) - f i U else f i U
    have hd (T : Finset (ι × κ)) :
        (∏ i ∈ s, f i ((insert (a, x) T).prodFiber i)) - (∏ i ∈ s, f i (T.prodFiber i)) =
          ∏ i ∈ s, g i (T.prodFiber i) := by
      conv_lhs => rw [← s.mul_prod_erase _ ha, ← s.mul_prod_erase (fun i => f i (T.prodFiber i)) ha]
      rw [← s.mul_prod_erase (fun i => g i (T.prodFiber i)) ha]
      simp only [prodFiber_insert, ite_true, g, sub_mul]
      have he (i : ι) (hi : i ∈ s.erase a) := ne_of_mem_erase hi
      simp [prod_congr rfl (fun i hi => ite_eq_right (he i hi)),
        prod_congr rfl (fun i hi => congrArg (f i) (ite_eq_right (he i hi)))]
    rw [subsetMobius_insert _ hp]
    simp_rw [hd]
    rw [ih g (fun p h => hS p (mem_insert_of_mem h))]
    refine prod_congr rfl fun i _ => ?_
    rw [prodFiber_insert]
    by_cases h : i = a
    · subst i
      simp [g, subsetMobius_insert _ hx]
    · simp [g, h]

end Cslib.BitString
