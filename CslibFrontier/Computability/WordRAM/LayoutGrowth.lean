/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutExpressionBank
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Algebra.Ring.Pi

/-!
# Arithmetic and width bounds for layout words

A register of a fixed program may contain a native expression, or it may carry a
polynomial bound relative to the input size. Both classes of functions are closed
under addition and multiplication. Membership of a dimension and its power of two
is tracked separately because exponentiation need not preserve polynomial growth.

## Main results

* `Dimension.add` combines two lane dimensions and their spans.
* `exists_bank_width` gives one word width for every register of a fixed finite bank.
-/

public section

namespace Cslib.WordRAM.LayoutExpression

variable {α : Type*}

/-- The natural-valued functions of the input represented by native expressions. -/
@[expose] def scalars {n : ℕ} (env : α → Fin n → ℕ) : Subsemiring (α → ℕ) where
  carrier := {f | Scalar env f}
  zero_mem' := Scalar.literal 0
  one_mem' := Scalar.literal 1
  add_mem' := Scalar.add
  mul_mem' := Scalar.mul

/-- A dimension is available together with the number of lanes it indexes. -/
structure Dimension (S : Subsemiring (α → ℕ)) (f : α → ℕ) : Prop where
  value : f ∈ S
  span : (fun x => 2 ^ f x) ∈ S

/-- Concatenating two lane indices multiplies their spans. -/
theorem Dimension.add {S : Subsemiring (α → ℕ)} {f g : α → ℕ}
    (hf : Dimension S f) (hg : Dimension S g) : Dimension S (f + g) := by
  refine ⟨S.add_mem hf.value hg.value, ?_⟩
  simp only [Pi.add_apply, pow_add]
  exact S.mul_mem hf.span hg.span

/-- Native expressions can form the span by shifting one. -/
theorem Scalar.dimension {n : ℕ} {env : α → Fin n → ℕ} {f : α → ℕ}
    (hf : Scalar env f) : Dimension (scalars env) f :=
  ⟨hf, hf.pow2⟩

/-- Inputs may have the same scale but different data. The exponent is uniform over
all of them, including those of scale zero. -/
@[expose] def polynomial (scale : α → ℕ) : Subsemiring (α → ℕ) where
  carrier := {f | ∃ k : ℕ, ∀ x, f x ≤ (scale x + 2) ^ k}
  zero_mem' := ⟨0, fun _ => Nat.zero_le _⟩
  one_mem' := ⟨0, fun _ => by simp⟩
  add_mem' := by
    rintro f g ⟨p, hf⟩ ⟨q, hg⟩
    refine ⟨p + q + 1, fun x => ?_⟩
    have pos : 0 < scale x + 2 := by omega
    have l := (hf x).trans (Nat.pow_le_pow_right pos (Nat.le_add_right p q))
    have r := (hg x).trans (Nat.pow_le_pow_right pos (Nat.le_add_left q p))
    rw [Pi.add_apply, pow_succ]
    exact (Nat.add_le_add l r).trans (by rw [← Nat.mul_two]; gcongr; omega)
  mul_mem' := by
    rintro f g ⟨p, hf⟩ ⟨q, hg⟩
    exact ⟨p + q, fun x => (Nat.mul_le_mul (hf x) (hg x)).trans_eq (pow_add ..).symm⟩

/-- A polynomial magnitude bound costs a constant multiple of the input word length. -/
theorem fits_of_polynomial_le {m s k w : ℕ} (h : m ≤ (s + 2) ^ k) (small : Fits w s) :
    Fits (k * (w + 1) + 1) m := by
  have pos := Nat.two_pow_pos w
  have room : s + 2 ≤ 2 ^ (w + 1) := by
    change s < 2 ^ w at small
    rw [pow_succ]
    omega
  have le := h.trans (Nat.pow_le_pow_left room k)
  change m < 2 ^ (k * (w + 1) + 1)
  rw [Nat.mul_comm k, pow_succ, pow_mul]
  have := pow_pos (Nat.two_pow_pos (w + 1)) k
  omega

/-- All words in a fixed finite bank fit at a common width depending only on the input
width. The bank may be empty. -/
theorem exists_bank_width {ι : Type*} [Finite ι] {s : α → ℕ} {f : α → ι → ℕ}
    (h : ∀ i, (fun x => f x i) ∈ polynomial s) :
    ∃ k : ℕ, ∀ x w, Fits w (s x) → ∀ i, Fits (k * (w + 1) + 1) (f x i) := by
  let := Fintype.ofFinite ι
  have ex (i : ι) : ∃ k : ℕ, ∀ x, f x i ≤ (s x + 2) ^ k := h i
  choose degree bound using ex
  refine ⟨Finset.univ.sup degree, fun x w hw i => fits_of_polynomial_le ?_ hw⟩
  exact (bound i x).trans (Nat.pow_le_pow_right (by omega)
    (Finset.le_sup (f := degree) (Finset.mem_univ i)))

end Cslib.WordRAM.LayoutExpression
