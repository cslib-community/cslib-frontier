/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import Mathlib.Analysis.Real.Sqrt
public import CslibFrontier.Foundations.CryptoNotes.Algebra.Graphs.MultigraphDefs
import CslibFrontier.Foundations.CryptoNotes.Algebra.Graphs.Multigraph
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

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

/-- The expander mixing lemma: between any two sets there is about as much weight as in a random
graph. -/
theorem mixing (h : Matrix.IsExpander A d μ) (hμ : 0 ≤ μ) (S T : Finset V) :
    |∑ v ∈ S, ∑ w ∈ T, A v w - d * #S * #T / Fintype.card V| ≤ μ * √(#S * #T) := by
  classical
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simpa [mulVec, dotProduct] using h.sq_sub_le (fun v =>
      if v ∈ S then 1 else 0) fun v => if v ∈ T then 1 else 0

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

protected theorem mul (h : Matrix.IsExpander A d μ) (k : Matrix.IsExpander B d' μ') :
    Matrix.IsExpander (A * B) (d * d') (μ * μ') where
  sum_row v := by
      rw [Finset.sum_congr rfl fun w _ =>
      Matrix.mul_apply]; rw [sum_comm]; simp only [← mul_sum, k.sum_row, ← sum_mul, h.sum_row]
  sum_col w := by
      rw [Finset.sum_congr rfl fun v _ =>
      Matrix.mul_apply]; rw [sum_comm]; simp only [← mul_sum, k.sum_col, ← sum_mul, h.sum_col]
  bound x hx := by
    rw [← mulVec_mulVec, mul_pow, mul_assoc]
    exact (h.bound _ (by
        simp [k.sum_mulVec, hx])).trans (mul_le_mul_of_nonneg_left (k.bound x hx) (sq_nonneg _))

protected theorem pow [DecidableEq V] (h : Matrix.IsExpander A d μ) : ∀ k : ℕ,
    Matrix.IsExpander (A ^ k) (d ^ k) (μ ^ k)
  | 0 =>
      ⟨fun v => by rw [pow_zero, pow_zero, Finset.sum_congr rfl fun w _ => Matrix.one_apply]; simp,
    fun w =>
        by rw [pow_zero, pow_zero, Finset.sum_congr rfl fun v _ => Matrix.one_apply]; simp, by simp⟩
  | k + 1 => by simpa only [pow_succ] using (h.pow k).mul h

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

namespace Multigraph
open _root_.Matrix Cslib.CryptoNotes.Matrix
variable {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E} {d : ℕ} {μ γ : ℝ}

theorem IsSpectralExpander.isExpander (h : G.IsSpectralExpander d μ) : Matrix.IsExpander
    (G.adjMatrix ℝ) d μ :=
  .of_symm G.transpose_adjMatrix (fun v => by rw [sum_adjMatrix, h.regular]) h.bound

/-- In a regular graph, the gap is the distance from the degree down to the second eigenvalue. -/
theorem IsRegularOfDegree.hasSpectralGap_iff (h : G.IsRegularOfDegree d) :
    G.HasSpectralGap (d - μ) ↔ ∀ x : V → ℝ, ∑ v, x v = 0 → x ⬝ᵥ G.adjMatrix ℝ *ᵥ x ≤ μ * (x ⬝ᵥ x) :=
        by
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  simp only [sum_sq_sub, h _, ← Finset.mul_sum, show ∑ v, x v * x v = x ⬝ᵥ x from rfl]
  constructor <;> intro <;> linarith

theorem IsSpectralExpander.hasSpectralGap (h : G.IsSpectralExpander d μ) : G.HasSpectralGap (d - μ)
    :=
  h.regular.hasSpectralGap_iff.2 fun x hx => (le_abs_self _).trans (h.bound x hx)

/-- The Poincaré inequality. -/
theorem HasSpectralGap.variance_le (h : G.HasSpectralGap γ) (x : V → ℝ) :
    γ * (∑ v, x v ^ 2 - (∑ v, x v) ^ 2 / Fintype.card V) ≤ ∑ e, (x (G.tail e) - x (G.head e)) ^ 2 :=
        by
  simpa only [dotProduct, ← pow_two, Fintype.sum_sq_sub_average,
      sub_sub_sub_cancel_right] using h _ (Fintype.sum_sub_average x)

theorem HasSpectralGap.le_card_cut (h : G.HasSpectralGap γ) (S : Finset V) :
    γ * (#S - #S ^ 2 / Fintype.card V) ≤ #(G.cut S) := by
  classical
  refine le_trans (by simp) ((h.variance_le fun v => if v ∈ S then 1 else 0).trans ?_)
  rw [card_cut, Nat.cast_sum]
  exact sum_le_sum fun e _ => by by_cases G.tail e ∈ S <;> by_cases G.head e ∈ S <;> simp [*]

/-- The easy half of Cheeger's inequality. -/
theorem HasSpectralGap.isEdgeExpander (h : G.HasSpectralGap γ) : G.IsEdgeExpander (γ / 2) :=
    fun S hS => by
  have h₀ : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  obtain hγ | hγ := le_total γ 0
  · exact le_trans (by nlinarith) (Nat.cast_nonneg _)
  have hS : (2 * #S : ℝ) ≤ Fintype.card V := by exact_mod_cast hS
  have : (#S ^ 2 / Fintype.card V : ℝ) ≤ #S / 2 :=
      div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith)
  nlinarith [h.le_card_cut S]

end Multigraph

end Cslib.CryptoNotes
