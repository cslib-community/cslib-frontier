/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.ModularPreorder

import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Equivalent
import Mathlib.Data.Fintype.Order
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Modular comparison is compatible with the product

Modular comparison (`Cslib.PartyTensor.ModularLe`, [OpenAI2026ArithmeticTensorGeometry,
Definition 5.1]) is compatible with the product of tensors [OpenAI2026ArithmeticTensorGeometry,
Lemma 5.2, *Semiring operations*]: if `X` is modularly below `Y`, then `X * Z` is modularly below
`Y * Z` for every rational tensor `Z`.

Suppose first that `Z` is integral with entries at most `2 ^ k` in absolute value. An
approximation of `X ^ n` from copies of `Y ^ n`, tensored with the identity on the labels of
`Z ^ n`, approximates `(X * Z) ^ n` from copies of `(Y * Z) ^ n` with the same heights
(`Cslib.PartyTensor.ModularApprox.exists_mul_right`). Both errors are multiplied by the entries
of `Z ^ n`. At the rate `c + k` the high error stays a multiple of `2 ^ ((c + k) n)`, and the
low error grows by at most `2 ^ (k n)`, so the approximation holds at the rate `c`. A general
`Z` is equivalent, under mutual restriction, to an integral multiple, and modular comparison
contains restriction and is transitive.

Rescaling a tensor needs a party to carry the scalar, so the statements assume that the set of
parties is nonempty. The paper works on at least two parties.

## Main results

* `Cslib.PartyTensor.ModularLe.mul_right`, `Cslib.PartyTensor.ModularLe.mul_left`: modular
  comparison is preserved by a product with a fixed tensor.
* `Cslib.PartyTensor.ModularLe.mul`: products of modular comparisons are modular comparisons.

## References

* [OpenAI2026ArithmeticTensorGeometry], Lemma 5.2.
-/

public section

namespace Cslib.PartyTensor

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

namespace ModularApprox

variable {X Y Z : PartyTensor ℚ I} {n c h : ℕ}

/-- The restriction of a modular approximation tensored with the identity on the labels of
`Z ^ n`: a restriction of copies of `(Y * Z) ^ n` to `(X * Z) ^ n`. -/
private def mulRightMap (A : ModularApprox X Y n c h) (Z : PartyTensor ℚ I) :
    LocalMap ℚ (unit ℚ I A.copies * (Y * Z) ^ n).Index ((X * Z) ^ n).Index :=
  ⟨fun p (x : Fin n → X.Index p × Z.Index p)
      (w : Fin A.copies × (Fin n → Y.Index p × Z.Index p)) =>
    A.map.matrix p (fun i => (x i).1) (w.1, fun i => (w.2 i).1) *
      if (fun i => (w.2 i).2) = (fun i => (x i).2) then 1 else 0⟩

/-- The restriction `A.mulRightMap Z` evaluates to the restriction of `A` times the entries of
`Z ^ n`. -/
private theorem eval_mulRightMap (A : ModularApprox X Y n c h) (Z : PartyTensor ℚ I)
    (x : ∀ p, ((X * Z) ^ n).Index p) :
    (A.mulRightMap Z).eval (unit ℚ I A.copies * (Y * Z) ^ n).entry x =
      A.map.eval (unit ℚ I A.copies * Y ^ n).entry (fun p i => (x p i).1) *
        (Z ^ n).entry (fun p i => (x p i).2) := by
  -- Split the input labels into labels of copies of `Y ^ n` and labels of `Z ^ n`.
  let e : (∀ p, (unit ℚ I A.copies * Y ^ n).Index p) × (∀ p, (Z ^ n).Index p) ≃
      ∀ p, (unit ℚ I A.copies * (Y * Z) ^ n).Index p :=
    { toFun := fun u p => ((u.1 p).1, fun i => ((u.1 p).2 i, u.2 p i))
      invFun := fun w => (fun p => ((w p).1, fun i => ((w p).2 i).1), fun p i => ((w p).2 i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold LocalMap.eval
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun u _ =>
    (Fintype.sum_eq_single (fun p i => (x p i).2) fun z hz => ?_).trans ?_
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 hz
    rw [prod_eq_zero (mem_univ p) (by simp [mulRightMap, e, hp]), zero_mul]
  · simp only [mulRightMap, e, Equiv.coe_fn_mk, ite_true, mul_one, mul_entry, Prod.mk.eta]
    rw [show ((Y * Z) ^ n).entry _ = _ from
      mul_pow_entry Y Z n fun p i => ((u p).2 i, (x p i).2)]
    ring

/-- **Product of a modular approximation with an integral tensor.** If `Z` is integral with
entries at most `2 ^ k` in absolute value, an approximation of `X ^ n` from copies of `Y ^ n` at
rate `c + k` gives an approximation of `(X * Z) ^ n` from as many copies of `(Y * Z) ^ n` at rate
`c`, with the same height. -/
theorem exists_mul_right {k : ℕ} (A : ModularApprox X Y n (c + k) h)
    (hZ : ∀ z, ∃ m : ℤ, Z.entry z = m) (hk : ∀ z, |Z.entry z| ≤ 2 ^ k) :
    ∃ B : ModularApprox (X * Z) (Y * Z) n c h, B.copies = A.copies := by
  choose m hm using hZ
  refine ⟨⟨A.copies, A.mulRightMap Z, fun p x w => ?_,
    fun x => 2 ^ (k * n) * A.high (fun p i => (x p i).1) * ∏ i, m (fun p => (x p i).2),
    fun x => ?_⟩, rfl⟩
  · have h01 : Cslib.IsDyadicOfHeight 0
        (if (fun i => (w.2 i).2) = (fun i => (x i).2) then (1 : ℚ) else 0) := by
      split_ifs
      exacts [Cslib.IsDyadicOfHeight.one 0, Cslib.IsDyadicOfHeight.zero 0]
    exact (A.isDyadicOfHeight p (fun i => (x i).1) (w.1, fun i => (w.2 i).1)).mul h01
  have hZn : (Z ^ n).entry (fun p i => (x p i).2) = ∏ i, (m (fun p => (x p i).2) : ℚ) := by
    change ∏ i : Fin n, Z.entry _ = _
    exact prod_congr rfl fun i _ => hm _
  have hZb : |(Z ^ n).entry (fun p i => (x p i).2)| ≤ 2 ^ (k * n) := by
    change |∏ i : Fin n, Z.entry _| ≤ _
    rw [abs_prod, pow_mul]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hk _).trans_eq (by simp)
  rw [mul_pow_entry, eval_mulRightMap]
  calc _ = |((X ^ n).entry (fun p i => (x p i).1) -
        A.map.eval (unit ℚ I A.copies * Y ^ n).entry (fun p i => (x p i).1) -
          2 ^ ((c + k) * n) * A.high (fun p i => (x p i).1)) *
        (Z ^ n).entry (fun p i => (x p i).2)| := by
        rw [hZn, add_mul, pow_add]
        push_cast
        ring_nf
    _ ≤ (2 ^ ((c + k) * n))⁻¹ * 2 ^ (k * n) := by
        rw [abs_mul]
        exact mul_le_mul (A.abs_low_le _) hZb (abs_nonneg _) (by positivity)
    _ = (2 ^ (c * n))⁻¹ := by
        rw [add_mul, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

end ModularApprox

/-- **Modular comparison is preserved by a product on the right**
[OpenAI2026ArithmeticTensorGeometry, Lemma 5.2, *Semiring operations*]. Rescale `Z` to an
integral tensor, then tensor each approximation with the identity on the labels of `Z ^ n` at a
rate that absorbs the entries of `Z ^ n`. -/
theorem ModularLe.mul_right [Nonempty I] {X Y : PartyTensor ℚ I} (h : ModularLe X Y)
    (Z : PartyTensor ℚ I) : ModularLe (X * Z) (Y * Z) := by
  obtain ⟨⟨e, he⟩, he'⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (S := ℚ) Z.entry
  set Z' := Z.withEntry fun z => (e : ℚ) * Z.entry z
  have hZZ' : AntisymmRel (· ≤ ·) Z' Z := antisymmRel_withEntry_mul Z
    (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 (mem_nonZeroDivisors_iff_ne_zero.1 he)))
  have hZ (z : ∀ p, Z'.Index p) : ∃ m : ℤ, Z'.entry z = m := by
    obtain ⟨m, hm⟩ := he' z
    exact ⟨m, by simpa [Z', zsmul_eq_mul] using hm.symm⟩
  obtain ⟨M, hM⟩ := Finite.exists_le fun z => |Z'.entry z|
  have hk (z) : |Z'.entry z| ≤ 2 ^ ⌈M⌉₊ :=
    (hM z).trans ((Nat.le_ceil M).trans (by exact_mod_cast Nat.lt_two_pow_self.le))
  refine (ModularLe.of_le (mul_le_mul_right hZZ'.2 X)).trans (ModularLe.trans (fun ε hε c _ => ?_)
    (ModularLe.of_le (mul_le_mul_right hZZ'.1 Y)))
  obtain ⟨H, hH⟩ := h ε hε (c + ⌈M⌉₊) (by omega)
  refine ⟨H, hH.mono fun n ⟨A, hA⟩ => ?_⟩
  obtain ⟨B, hB⟩ := A.exists_mul_right hZ hk
  exact ⟨B, hB ▸ hA⟩

/-- **Modular comparison is preserved by a product on the left**
[OpenAI2026ArithmeticTensorGeometry, Lemma 5.2, *Semiring operations*]. The product is
commutative up to mutual restriction. -/
theorem ModularLe.mul_left [Nonempty I] {X Y : PartyTensor ℚ I} (h : ModularLe X Y)
    (Z : PartyTensor ℚ I) : ModularLe (Z * X) (Z * Y) :=
  (ModularLe.of_le (antisymmRel_mul_comm Z X).1).trans
    ((h.mul_right Z).trans (ModularLe.of_le (antisymmRel_mul_comm Y Z).1))

/-- **Products of modular comparisons** [OpenAI2026ArithmeticTensorGeometry, Lemma 5.2,
*Semiring operations*]: if `X` is modularly below `Y` and `X'` below `Y'`, then `X * X'` is
modularly below `Y * Y'`. -/
theorem ModularLe.mul [Nonempty I] {X Y X' Y' : PartyTensor ℚ I} (h : ModularLe X Y)
    (h' : ModularLe X' Y') : ModularLe (X * X') (Y * Y') :=
  (h.mul_right X').trans (h'.mul_left Y)

end Cslib.PartyTensor
