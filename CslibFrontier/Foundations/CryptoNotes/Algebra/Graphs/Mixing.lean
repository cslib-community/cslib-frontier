/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import CslibFrontier.Init -- shake: keep
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Data.Sym.Sym2.Init

/-! # The expander mixing lemma, and vertex and edge expansion from eigenvalues

The lemmas are proved for any matrix with constant row and column sums, so they cover weighted and
directed graphs too.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Finset

namespace Matrix
open _root_.Matrix Cslib.CryptoNotes.Matrix
variable {V : Type*} [Fintype V] {A B : Matrix V V ℝ} {d d' μ μ' : ℝ}

/-- All rows and columns sum to `d`, and on the vectors orthogonal to the constants the matrix has
norm at most `|μ|`. -/
structure IsExpander (A : Matrix V V ℝ) (d μ : ℝ) : Prop where
  sum_row : ∀ v, ∑ w, A v w = d
  sum_col : ∀ w, ∑ v, A v w = d
  bound : ∀ x : V → ℝ, ∑ v, x v = 0 → ∑ v, (A *ᵥ x) v ^ 2 ≤ μ ^ 2 * ∑ v, x v ^ 2

theorem _root_.Cslib.CryptoNotes.Fintype.sum_sub_average (x : V → ℝ) : ∑ v, (x v - (∑ w,
    x w) / Fintype.card V) = 0 := by
  cases isEmpty_or_nonempty V
  · simp
  have : (Fintype.card V : ℝ) ≠ 0 := by simp
  simp [sum_sub_distrib, mul_div_cancel₀ _ this]

theorem _root_.Cslib.CryptoNotes.Fintype.sum_sq_sub_const (x : V → ℝ) (m : ℝ) :
    ∑ v, (x v - m) ^ 2 = ∑ v, x v ^ 2 - 2 * (∑ v, x v) * m + Fintype.card V * m ^ 2 := by
  simp [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]

theorem _root_.Cslib.CryptoNotes.Fintype.sum_sq_sub_average (x : V → ℝ) :
    ∑ v, (x v - (∑ w, x w) / Fintype.card V) ^ 2 = ∑ v, x v ^ 2 - (∑ v, x v) ^ 2 / Fintype.card V :=
        by
  cases isEmpty_or_nonempty V
  · simp
  have : (Fintype.card V : ℝ) ≠ 0 := by simp
  rw [Fintype.sum_sq_sub_const]; field_simp; ring

namespace IsExpander

theorem sum_mulVec (h : Matrix.IsExpander A d μ) (x : V → ℝ) : ∑ v, (A *ᵥ x) v = d * ∑ v, x v := by
  simp only [mulVec, dotProduct]
  rw [sum_comm, mul_sum]
  simp only [← sum_mul, h.sum_col]

/-- The matrix multiplies the variance by at most `μ ^ 2`. -/
theorem sum_sq_sub_le (h : Matrix.IsExpander A d μ) (x : V → ℝ) :
    ∑ v, ((A *ᵥ x) v - d * (∑ w, x w) / Fintype.card V) ^ 2 ≤ μ ^ 2 * (∑ v, x v ^ 2 - (∑ v,
        x v) ^ 2 / Fintype.card V) := by
  rw [← Fintype.sum_sq_sub_average]
  refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) (h.bound _ (Fintype.sum_sub_average x))
  simp only [mulVec, dotProduct, mul_sub, sum_sub_distrib, ← sum_mul, h.sum_row, mul_div_assoc]

theorem sum_sq_le (h : Matrix.IsExpander A d μ) (x : V → ℝ) :
    ∑ v, (A *ᵥ x) v ^ 2 ≤ μ ^ 2 * ∑ v, x v ^ 2 + (d ^ 2 - μ ^ 2) * (∑ v,
        x v) ^ 2 / Fintype.card V := by
  have := h.sum_sq_sub_le x
  rw [← h.sum_mulVec, Fintype.sum_sq_sub_average, h.sum_mulVec] at this
  simp only [div_eq_mul_inv] at this ⊢
  linarith

/-- The expander mixing lemma for vectors. -/
theorem sq_sub_le (h : Matrix.IsExpander A d μ) (x y : V → ℝ) :
    (x ⬝ᵥ A *ᵥ y - d * (∑ v, x v) * (∑ v, y v) / Fintype.card V) ^ 2 ≤ μ ^ 2 * ((∑ v,
        x v ^ 2) * ∑ v, y v ^ 2) := calc
  _ = (∑ v, x v * ((A *ᵥ y) v - d * (∑ w, y w) / Fintype.card V)) ^ 2 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, dotProduct]; ring
  _ ≤ (∑ v, x v ^ 2) * ∑ v, ((A *ᵥ y) v - d * (∑ w, y w) / Fintype.card V) ^ 2 :=
      sum_mul_sq_le_sq_mul_sq ..
  _ ≤ (∑ v, x v ^ 2) * (μ ^ 2 * ∑ v, y v ^ 2) :=
      mul_le_mul_of_nonneg_left ((h.sum_sq_sub_le y).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by
        positivity)) (sq_nonneg _))) (sum_nonneg fun _ _ => sq_nonneg _)
  _ = _ := by ring

/-- Tanner's bound on the size of a set `N` that contains all the neighbors of `T`. -/
theorem tanner (h : Matrix.IsExpander A d μ) {T N : Finset V} (hT : T.Nonempty) (hN : ∀ v ∉ N,
    ∀ w ∈ T, A v w = 0) :
    d ^ 2 * #T ≤ #N * (μ ^ 2 + (d ^ 2 - μ ^ 2) * #T / Fintype.card V) := by
  classical
  let x : V → ℝ := fun v => if v ∈ T then 1 else 0
  have h₁ : ∑ v, x v = #T := by simp [x]
  have h₂ : ∑ v, x v ^ 2 = #T := by simp [x]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun v => if v ∈ N then (1 : ℝ) else 0) (A *ᵥ x)
  rw [sum_congr rfl (g := A *ᵥ x) fun v _ =>
      ?_, h.sum_mulVec, show ∑ v, (if v ∈ N then (1 : ℝ) else 0) ^ 2 = #N by simp] at cs
  · replace cs := cs.trans (mul_le_mul_of_nonneg_left (h.sum_sq_le x) (Nat.cast_nonneg _))
    rw [h₁, h₂] at cs
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < #T by exact_mod_cast hT.card_pos)
    simp only [div_eq_mul_inv] at cs ⊢
    linarith
  · by_cases hv : v ∈ N
    · simp [hv]
    · simp [hv, mulVec, dotProduct, x, sum_eq_zero (hN v hv)]

/-- For a symmetric matrix it is enough to bound the quadratic form. -/
theorem of_symm (hs : Aᵀ = A) (hd : ∀ v, ∑ w, A v w = d)
    (h : ∀ x : V → ℝ, ∑ v, x v = 0 → |x ⬝ᵥ A *ᵥ x| ≤ μ * (x ⬝ᵥ x)) : Matrix.IsExpander A d μ := by
  have hc (w) : ∑ v, A v w = d := by rw [← hs]; exact hd w
  refine ⟨hd, hc, fun x hx => ?_⟩
  obtain ⟨y, e⟩ : ∃ y, A *ᵥ x = y := ⟨_, rfl⟩
  have hy : ∑ v, y v = 0 := by
    simp only [← e, mulVec, dotProduct]; rw [sum_comm]; simp [← sum_mul, hc, ← mul_sum, hx]
  have swap : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e]
  have polar (t : ℝ) : 2 * t * (y ⬝ᵥ y) ≤ μ * (t ^ 2 * (x ⬝ᵥ x) + y ⬝ᵥ y) := by
    have h₁ := (abs_le.1 (h (t • x + y) (by simp [sum_add_distrib, ← mul_sum, hx, hy]))).2
    have h₂ := (abs_le.1 (h (t • x - y) (by simp [sum_sub_distrib, ← mul_sum, hx, hy]))).1
    simp only [mulVec_add, mulVec_sub, mulVec_smul, e, dotProduct_add, add_dotProduct,
        dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, swap, smul_eq_mul, dotProduct_comm y x] at h₁ h₂
    linarith
  have sq (z : V → ℝ) : ∑ v, z v ^ 2 = z ⬝ᵥ z := by simp only [dotProduct, pow_two]
  have nn (z : V → ℝ) : 0 ≤ z ⬝ᵥ z := sum_nonneg fun _ _ => mul_self_nonneg _
  rw [e, sq, sq]
  obtain hμ | hμ := le_or_gt μ 0
  · linarith [polar 1, mul_nonneg (sq_nonneg μ) (nn x),
      mul_nonneg (neg_nonneg.2 hμ) (add_nonneg (nn x) (nn y))]
  · exact le_of_mul_le_mul_left (by linarith [polar μ]) hμ

end IsExpander
end Matrix

end Cslib.CryptoNotes
