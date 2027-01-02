/-
Copyright (c) 2026 Anthropic, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.FourierDegree
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Few bits turn a vector-valued polynomial of low degree

A map `P` from the cube `ι → Bool` to a real inner product space has *degree at most `D`* when
every component `x ↦ ⟪v, P x⟫` lies in `BitString.lowDegree ℝ ι D`. A flip of bit `i` *turns*
`P` at `x` by the angle between `P x` and `P (update x i (!x i))`.

Degree bounds total influence (`BitString.totalInfluence_le_mul_expect_sq_of_degree`): the
squared flip differences of a real function of degree at most `D` add up to at most `4 D` times
its squared values (`BitString.sum_sum_sq_sub_update_not_le`). Applied to the tensor product of a
family of maps `P p`, whose length is the product of their lengths and whose turning angle is at
least that of every factor, this bounds the average number of bits that turn some member of the
family, weighted by the product of their squared lengths, by four times their total degree
(`BitString.sum_mul_sum_sup_sin_sq_angle_le`). This is Lemma 3.1 of the note on threshold
circuits for parity [AnthropicCryptoNotes2026ParityThreshold].

## Main results

* `Cslib.BitString.sum_sum_sq_sub_update_not_le`: degree bounds the squared flip differences.
* `Cslib.BitString.sum_mul_sum_sup_sin_sq_angle_le`: Lemma 3.1, few bits turn a family of
  vector-valued maps of low total degree.

## References

* [Anthropic, *How Many Threshold Gates Parity Needs*, Lemma 3.1 and equation (3.1)]
  [AnthropicCryptoNotes2026ParityThreshold]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function Real InnerProductGeometry RealInnerProductSpace
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- A flip difference is twice the derivative. -/
private theorem sq_sub_update_not (F : (ι → Bool) → ℝ) (i : ι) (x : ι → Bool) :
    (F x - F (update x i (!x i))) ^ 2 = 4 * derivative i F x ^ 2 := by
  unfold derivative
  cases h : x i
  · rw [show update x i false = x from update_eq_self_iff.2 h.symm, Bool.not_false]
    ring
  · rw [show update x i true = x from update_eq_self_iff.2 h.symm, Bool.not_true]
    ring

/-- **Degree bounds the squared flip differences**: for a real function `F` of degree at most
`D`, `∑ x, ∑ i, (F x - F (flip i x))² ≤ 4 D ∑ x, F x²`. -/
theorem sum_sum_sq_sub_update_not_le {F : (ι → Bool) → ℝ} {D : ℕ} (hF : F ∈ lowDegree ℝ ι D) :
    ∑ x, ∑ i, (F x - F (update x i (!x i))) ^ 2 ≤ 4 * D * ∑ x, F x ^ 2 := by
  have h := totalInfluence_le_mul_expect_sq_of_degree F hF
  have card : (0 : ℝ) < Fintype.card (ι → Bool) := Nat.cast_pos.2 Fintype.card_pos
  simp only [totalInfluence, influence, Fintype.expect_eq_sum_div_card, ← sum_div,
    mul_div_assoc'] at h
  rw [div_le_div_iff_of_pos_right card] at h
  simp only [sq_sub_update_not, ← mul_sum]
  rw [sum_comm]
  linarith

/-! ### Tensor products in coordinates -/

section Tensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The distance from `v` to the line through `v'` is at most its distance to `v'`. -/
private theorem norm_sq_mul_sin_sq_le (v v' : V) :
    ‖v‖ ^ 2 * sin (angle v v') ^ 2 ≤ ‖v - v'‖ ^ 2 := by
  rw [norm_sub_sq_real, ← cos_angle_mul_norm_mul_norm, sin_sq]
  nlinarith [sq_nonneg (‖v‖ * cos (angle v v') - ‖v'‖)]

variable {δ : Type*} [Fintype δ] {E : δ → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)]
  [∀ p, FiniteDimensional ℝ (E p)]

/-- The tensor product of a family of vectors, in orthonormal coordinates. -/
private noncomputable def tensor (v : ∀ p, E p) :
    EuclideanSpace ℝ (∀ p, Fin (Module.finrank ℝ (E p))) :=
  WithLp.toLp 2 fun a => ∏ p, ⟪stdOrthonormalBasis ℝ (E p) (a p), v p⟫

private theorem inner_tensor [DecidableEq δ] (v v' : ∀ p, E p) :
    ⟪tensor v, tensor v'⟫ = ∏ p, ⟪v p, v' p⟫ := by
  rw [← prod_congr rfl fun p _ => (stdOrthonormalBasis ℝ (E p)).sum_inner_mul_inner (v p) (v' p),
    Fintype.prod_sum]
  simp [tensor, PiLp.inner_apply, prod_mul_distrib, real_inner_comm, mul_comm]

private theorem norm_tensor [DecidableEq δ] (v : ∀ p, E p) : ‖tensor v‖ = ∏ p, ‖v p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← prod_pow]
  simp only [← real_inner_self_eq_norm_sq, inner_tensor]

/-- Whatever turns one factor turns the tensor product, since the cosines multiply. -/
private theorem sin_sq_le_sin_sq_tensor [DecidableEq δ] (v v' : ∀ p, E p) (p : δ) :
    sin (angle (v p) (v' p)) ^ 2 ≤ sin (angle (tensor v) (tensor v')) ^ 2 := by
  have hcos : cos (angle (tensor v) (tensor v')) = ∏ p, cos (angle (v p) (v' p)) := by
    simp only [cos_angle, inner_tensor, norm_tensor, prod_div_distrib, prod_mul_distrib]
  rw [sin_sq, sin_sq, sub_le_sub_iff_left, hcos, ← prod_pow,
    Fintype.prod_eq_mul_prod_compl p]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (prod_le_one₀ (fun _ _ => sq_nonneg _) fun _ _ => cos_sq_le_one _)

/-- **Lemma 3.1 (few bits turn a polynomial of low degree)**: let `P p` be maps from the cube to
real inner product spaces whose components have degree at most `deg p`. Weight each input `x` by
the product of the squared lengths `‖P p x‖²`. The weighted average of the number of bits `i` whose
flip turns some `P p`, each counted by the largest `sin²` of its turning angles, is at most four
times the total degree [AnthropicCryptoNotes2026ParityThreshold]. -/
theorem sum_mul_sum_sup_sin_sq_angle_le [Nonempty δ] (P : ∀ p, (ι → Bool) → E p) (deg : δ → ℕ)
    (hP : ∀ p (v : E p), (fun x => ⟪v, P p x⟫) ∈ lowDegree ℝ ι (deg p)) :
    ∑ x, (∏ p, ‖P p x‖ ^ 2) * ∑ i, univ.sup' univ_nonempty
        (fun p => sin (angle (P p x) (P p (update x i (!x i)))) ^ 2) ≤
      4 * (∑ p, deg p : ℕ) * ∑ x, ∏ p, ‖P p x‖ ^ 2 := by
  classical
  let Φ (x : ι → Bool) := tensor fun p => P p x
  have length (x : ι → Bool) : ∏ p, ‖P p x‖ ^ 2 = ‖Φ x‖ ^ 2 := by
    rw [norm_tensor, prod_pow]
  have low (a) : (fun x => Φ x a) ∈ lowDegree ℝ ι (∑ p, deg p) := by
    convert prod_mem_lowDegree_sum univ
      (fun p _ => hP p (stdOrthonormalBasis ℝ (E p) (a p))) using 1
    funext x
    simp only [Φ, tensor, Finset.prod_apply]
  have vec : ∑ x, ∑ i, ‖Φ x - Φ (update x i (!x i))‖ ^ 2 ≤
      4 * (∑ p, deg p : ℕ) * ∑ x, ‖Φ x‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm, sum_comm (f := fun x a => Φ x a ^ 2),
      mul_sum]
    exact sum_le_sum fun a _ => sum_sum_sq_sub_update_not_le (low a)
  simp only [length]
  refine le_trans (sum_le_sum fun x _ => ?_) vec
  rw [mul_sum]
  refine sum_le_sum fun i _ => le_trans ?_ (norm_sq_mul_sin_sq_le _ _)
  exact mul_le_mul_of_nonneg_left
    (sup'_le _ _ fun p _ => sin_sq_le_sin_sq_tensor (P · x) (P · (update x i (!x i))) p)
    (sq_nonneg _)

end Tensor

end Cslib.BitString
