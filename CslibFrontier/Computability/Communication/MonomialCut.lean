/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank of a polynomial across a split of its variables

The matrix with entry `p.eval (Sum.elim (x a) (y b))` factors as `U * V`. The columns are indexed
by the image of `p.support` under a key on monomials, and the row factor depends only on that key.
Over a commutative semiring with the strong rank condition, `Matrix.rank_mul_le_left` and
`Matrix.rank_le_card_width` bound the rank by the number of keys. `MvPolynomial.eval_eq` multiplies
only over the finite support of each monomial, so `α`, `β`, and the row index need not be finite.

Monomials are keyed by the support of the exponent vector on `α`. For an input read from a bit,
`bitVal b ^ k = bitVal b` for `k ≥ 1`, so the row factor on `α` depends only on that support.
The input on `β` is an arbitrary map into `F`
(`rank_bitVal_eval_le_ncard_support_comapDomain_inl`). That support count can be strictly smaller
than the number of exponent vectors.

To our knowledge this bound is not a numbered theorem of a cited source. It is the factorization
above together with `Matrix.rank_mul_le_left` and `Matrix.rank_le_card_width`. It does not assume
a degree restriction, so it applies in particular to multilinear polynomials. It does not claim
that the rank equals the count: grouped coefficients can cancel.
The communication matrix of a Boolean function is `Cslib.Communication.communicationMatrix`.
This file makes no running-time claim.

## Main results

* `Cslib.Communication.rank_bitVal_eval_le_ncard_support_comapDomain_inl`: when the `α` input is
  read from bits and the `β` input is any map into `F`, the rank is at most the number of distinct
  supports of the exponent vectors on `α`.
-/

public section

namespace Cslib.Communication

open Finset Finsupp Matrix MvPolynomial Cslib.BitString

variable {α β F : Type*}

/-- Exponent vector of a monomial on the `α` summand. -/
private noncomputable abbrev aliceExponent (m : (α ⊕ β) →₀ ℕ) : α →₀ ℕ :=
  m.comapDomain Sum.inl Sum.inl_injective.injOn

/-- Exponent vector of a monomial on the `β` summand. -/
private noncomputable abbrev bobExponent (m : (α ⊕ β) →₀ ℕ) : β →₀ ℕ :=
  m.comapDomain Sum.inr Sum.inr_injective.injOn

variable [CommSemiring F]

private theorem prod_eval_eq_alice_mul_bob (x : α → F) (y : β → F) (m : (α ⊕ β) →₀ ℕ) :
    (∏ i ∈ m.support, Sum.elim x y i ^ m i) =
      (∏ a ∈ (aliceExponent m).support, x a ^ aliceExponent m a) *
        ∏ b ∈ (bobExponent m).support, y b ^ bobExponent m b := by
  simpa [Finsupp.prod, Sum.elim_inl, Sum.elim_inr] using
    prod_sumElim (aliceExponent m) (bobExponent m) fun i k => Sum.elim x y i ^ k

/-- On bits, `v ^ k = v` for `k ≠ 0`.
`Cslib.BitString.bitVal_pow` is the same fact for a commutative ring. -/
private theorem bitVal_pow_ne_zero (b : Bool) {k : ℕ} (hk : k ≠ 0) :
    bitVal F b ^ k = bitVal F b := by
  cases b <;> simp [hk]

variable {X Y : Type*} [StrongRankCondition F] [Finite Y]

/-- Rank of `(a, b) ↦ p.eval (Sum.elim (x a) (y b))`, grouped by `key`.

`u a (key m)` must equal the product over the `α` variables on `p.support`. One use of
`Finset.sum_fiberwise_of_maps_to`, starting from `MvPolynomial.eval_eq` and
`prod_eval_eq_alice_mul_bob`, writes the matrix as `U * V`. -/
private theorem rank_le_ncard_of_key {κ : Type*} (p : MvPolynomial (α ⊕ β) F)
    (x : X → α → F) (y : Y → β → F) (key : ((α ⊕ β) →₀ ℕ) → κ) (u : X → κ → F)
    (hagree : ∀ a, ∀ m ∈ p.support,
      u a (key m) = ∏ i ∈ (aliceExponent m).support, x a i ^ aliceExponent m i) :
    (of fun a b => p.eval (Sum.elim (x a) (y b))).rank ≤
      (key '' (p.support : Set ((α ⊕ β) →₀ ℕ))).ncard := by
  classical
  let parts := p.support.image key
  let U : Matrix X parts F := of fun a k => u a k.val
  let V : Matrix parts Y F :=
    of fun k b =>
      ∑ m ∈ p.support with key m = k.val,
        p.coeff m * ∏ j ∈ (bobExponent m).support, y b j ^ bobExponent m j
  have hUV : of (fun a b => p.eval (Sum.elim (x a) (y b))) = U * V := by
    ext a b
    rw [Matrix.of_apply, Matrix.mul_apply, eval_eq]
    simp only [U, V, Matrix.of_apply]
    rw [show ∑ m ∈ p.support, p.coeff m * ∏ i ∈ m.support, Sum.elim (x a) (y b) i ^ m i =
        ∑ m ∈ p.support,
          u a (key m) * (p.coeff m * ∏ j ∈ (bobExponent m).support, y b j ^ bobExponent m j) by
      refine sum_congr rfl fun m hm => ?_
      rw [prod_eval_eq_alice_mul_bob, mul_left_comm, ← hagree a m hm]]
    rw [← sum_fiberwise_of_maps_to (fun m hm => mem_image_of_mem key hm)]
    refine Eq.trans ?_ (sum_coe_sort parts fun k =>
      u a k * ∑ m ∈ p.support with key m = k,
        p.coeff m * ∏ j ∈ (bobExponent m).support, y b j ^ bobExponent m j).symm
    refine sum_congr rfl fun k _ => ?_
    rw [show ∑ m ∈ p.support with key m = k,
          u a (key m) * (p.coeff m * ∏ j ∈ (bobExponent m).support, y b j ^ bobExponent m j) =
        ∑ m ∈ p.support with key m = k,
          u a k * (p.coeff m * ∏ j ∈ (bobExponent m).support, y b j ^ bobExponent m j) by
      refine sum_congr rfl fun m hm => ?_
      rw [(mem_filter.mp hm).2]]
    rw [← Finset.mul_sum]
  calc (of fun a b => p.eval (Sum.elim (x a) (y b))).rank
      ≤ parts.card := by
          rw [hUV]
          exact (Matrix.rank_mul_le_left U V).trans
            ((Matrix.rank_le_card_width U).trans_eq (Fintype.card_coe parts))
    _ = (↑parts : Set κ).ncard := by rw [Set.ncard_coe_finset]
    _ = (key '' (p.support : Set ((α ⊕ β) →₀ ℕ))).ncard := by rw [coe_image]

/-- When the `α` input is read from bits, the rank is at most the number of distinct supports
of the exponent vectors on `α`. The `β` input is an arbitrary map into `F`.

Positive powers do not change a bit (`bitVal b ^ k = bitVal b` for `k ≥ 1`), so the `α` row
factor depends only on the support. -/
theorem rank_bitVal_eval_le_ncard_support_comapDomain_inl (p : MvPolynomial (α ⊕ β) F)
    (x : X → α → Bool) (y : Y → β → F) :
    (of fun a b => p.eval (Sum.elim (fun i => bitVal F (x a i)) (y b))).rank ≤
      ((fun m => (m.comapDomain Sum.inl Sum.inl_injective.injOn).support) ''
        (p.support : Set ((α ⊕ β) →₀ ℕ))).ncard :=
  rank_le_ncard_of_key p (fun a i => bitVal F (x a i)) y
    (fun m => (aliceExponent m).support) (fun a S => ∏ i ∈ S, bitVal F (x a i))
    fun a _ _ => prod_congr rfl fun i hi =>
      (bitVal_pow_ne_zero (x a i) (mem_support_iff.mp hi)).symm

end Cslib.Communication
