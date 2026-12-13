/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField

/-!
# Bit-coordinate linearity in explicit binary fields

`Cslib.BinaryField.equivBits` identifies `BinaryField w` with `BitString w` via the power basis
`BinaryField.basis hw`. Because multiplication by a fixed scalar is `𝔽₂`-linear, every bit of a
scalar product or linear combination in `BinaryField w` is a fixed Boolean-ring dot product or
`parityOn` of the input coordinate bits.

## Main results

* `Cslib.BinaryField.equivBits_ite_one_zero`: bit `0` of `equivBits hw` distinguishes `1` from `0`.
* `Cslib.BinaryField.equivBits_mul_eq_sum`: bit `j₀` of `c * a` is the Boolean-ring dot product of
  the coordinate bits of `a` with bit `j₀` of `c * basis hw b`.
* `Cslib.BinaryField.equivBits_sum_mul_eq_parityOn`: bit `j₀` of a fixed `BinaryField w`-linear
  combination `∑ i, lam i * g i` equals `parityOn` on the active basis-bit pairs.
-/

public section

namespace Cslib.BinaryField

open Finset BitString

/-- Bit `0` of `BinaryField.equivBits hw` distinguishes `1 : BinaryField w` (`true`) from
`0 : BinaryField w` (`false`). -/
theorem equivBits_ite_one_zero {w : ℕ} (hw : w ≠ 0) (b : Bool) :
    equivBits hw (if b then (1 : BinaryField w) else 0) ⟨0, Nat.pos_of_ne_zero hw⟩ = b := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, map_zero]
    rfl
  · simp only [↓reduceIte]
    have hdeg : (1 : Polynomial (ZMod 2)).degree < w := by
      rw [Polynomial.degree_one]
      exact_mod_cast Nat.pos_of_ne_zero hw
    rw [show (1 : BinaryField w) = AdjoinRoot.mk (leastIrreducible w) 1 from rfl,
      equivBits_mk hw hdeg ⟨0, Nat.pos_of_ne_zero hw⟩]
    simp only [Polynomial.coeff_one, ↓reduceIte, map_one, Bool.one_eq_true]

/-- Multiplication by a fixed scalar in `BinaryField w` expresses bit `j₀` of the product as a
Boolean-ring dot product of the input bits. -/
theorem equivBits_mul_eq_sum {w : ℕ} (hw : w ≠ 0) (c a : BinaryField w) (j₀ : Fin w) :
    equivBits hw (c * a) j₀ =
      ∑ b : Fin w, (equivBits hw (c * basis hw b) j₀ && equivBits hw a b) := by
  have ha : a = ∑ b : Fin w, bitEquiv.symm (equivBits hw a b) • basis hw b := by
    rw [← equivBits_symm_apply hw, AddEquiv.symm_apply_apply]
  conv_lhs => rw [ha, mul_sum, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun b _ => ?_
  cases hbit : equivBits hw a b
  · simp only [bitEquiv_symm_false, zero_smul, mul_zero, map_zero, Bool.and_false]
    rfl
  · simp only [bitEquiv_symm_true, one_smul, Bool.and_true]

/-- Bit `j₀` of a fixed `BinaryField w`-linear combination `∑ i, lam i * g i` equals `parityOn`
applied to the flattened bits of `g` at the active `(i, b)` pairs. -/
theorem equivBits_sum_mul_eq_parityOn {w : ℕ} {ι : Type*} [Fintype ι] (hw : w ≠ 0)
    (lam g : ι → BinaryField w) (j₀ : Fin w) :
    equivBits hw (∑ i, lam i * g i) j₀ =
      parityOn (univ.filter fun p : ι × Fin w =>
          equivBits hw (lam p.1 * basis hw p.2) j₀ = true)
        (fun p : ι × Fin w => equivBits hw (g p.1) p.2) := by
  rw [map_sum, Finset.sum_apply, parityOn_eq_sum, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [equivBits_mul_eq_sum hw (lam i) (g i) j₀]
  refine sum_congr rfl fun b _ => ?_
  cases equivBits hw (lam i * basis hw b) j₀ <;> rfl

end Cslib.BinaryField
