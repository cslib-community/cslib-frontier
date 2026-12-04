/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricted Isometry Property and Sparse Recovery

This module formalizes the Restricted Isometry Property (RIP) and the core sparse-recovery
guarantees of compressed sensing from [ShalevShwartzBenDavid2014], Chapter 23, Section 23.3
(pp. 330–337):

* **Definition 23.5 (`IsRIP`):** a sensing matrix `W : Matrix ι κ ℝ` satisfies `(ε, s)`-RIP when
  `(1 - ε) * l2NormSq u ≤ l2NormSq (W *ᵥ u) ≤ (1 + ε) * l2NormSq u` for every `s`-sparse
  vector `u` (`supportCard u ≤ s`).
* **Theorem 23.6 (`eq_of_isRIP_l0`):** every `(ε, 2 * s)`-RIP matrix with `ε < 1` recovers any
  `s`-sparse vector uniquely via `ℓ₀` sparsity (`supportCard x' ≤ s` and `W *ᵥ x' = W *ᵥ x`
  implies `x' = x`).
* **Lemma 23.10 (`abs_inner_le_of_isRIP_disjoint`, §23.3.1, p. 333):** under `(ε, 2 * s)`-RIP,
  disjoint `s`-sparse supports remain nearly orthogonal under `W`:
  `|(W *ᵥ restrict I u) ⬝ᵥ (W *ᵥ restrict J v)| ≤`
  `ε * l2Norm (restrict I u) * l2Norm (restrict J v)`.
* **Theorem 23.8 (`l2Norm_sub_le_of_isRIP_l1`, `l1Norm_sub_le_of_isRIP_l1`):** under
  `(ε, 2 * s)`-RIP with `0 ≤ ε < 1 / (1 + Real.sqrt 2)`, any vector `x'` matching
  `W *ᵥ x' = W *ᵥ x` with `l1Norm x' ≤ l1Norm x` satisfies the Candès-style stability bounds
  `l1Norm (x' - x) ≤ C(ε) * l1Norm (x - z)` and (when `0 < s`)
  `l2Norm (x' - x) ≤ C(ε) * (l1Norm (x - z) / Real.sqrt s)` with
  `C(ε) = 2 * (1 + (Real.sqrt 2 - 1) * ε) / (1 - (1 + Real.sqrt 2) * ε)`
  for every `s`-sparse approximation `z`.
* **Theorem 23.7 (`eq_of_isRIP_l1`):** exact `ℓ₁` (basis pursuit) recovery of every `s`-sparse
  vector under `(ε, 2 * s)`-RIP when `ε < 1 / (1 + Real.sqrt 2)`.

## Main definitions

* `Cslib.MachineLearning.CompressedSensing.supportCard`
* `Cslib.MachineLearning.CompressedSensing.l1Norm`
* `Cslib.MachineLearning.CompressedSensing.l2NormSq`
* `Cslib.MachineLearning.CompressedSensing.l2Norm`
* `Cslib.MachineLearning.CompressedSensing.restrict`
* `Cslib.MachineLearning.CompressedSensing.IsRIP`

## Main results

* `Cslib.MachineLearning.CompressedSensing.IsRIP.mono`
* `Cslib.MachineLearning.CompressedSensing.IsRIP.mono_eps`
* `Cslib.MachineLearning.CompressedSensing.eq_of_isRIP_l0`
* `Cslib.MachineLearning.CompressedSensing.abs_inner_le_of_isRIP_disjoint`
* `Cslib.MachineLearning.CompressedSensing.l2Norm_sub_le_of_isRIP_l1`
* `Cslib.MachineLearning.CompressedSensing.l1Norm_sub_le_of_isRIP_l1`
* `Cslib.MachineLearning.CompressedSensing.eq_of_isRIP_l1`

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Chapter 23, Section 23.3, pp. 330–337 (Theorem 23.6 p.
  331; Theorems 23.7 and 23.8 p. 332; Lemma 23.10 §23.3.1, p. 333).
-/

public section

namespace Cslib.MachineLearning.CompressedSensing

open scoped Matrix

/-! ### Sparsity, norms, and coordinate restriction -/

section Norms

variable {κ : Type*} [Fintype κ]

/-- Number of nonzero coordinates (`‖v‖₀`) of `v : κ → ℝ`. -/
@[expose] noncomputable def supportCard (v : κ → ℝ) : ℕ :=
  (Finset.univ.filter fun j => v j ≠ 0).card

/-- `ℓ₁`-norm `∑ j, |v j|` of `v : κ → ℝ`. -/
@[expose] def l1Norm (v : κ → ℝ) : ℝ :=
  ∑ j, |v j|

/-- Squared Euclidean (`ℓ₂`) norm `∑ j, v j ^ 2` of `v : κ → ℝ`. -/
@[expose] def l2NormSq (v : κ → ℝ) : ℝ :=
  ∑ j, v j ^ 2

/-- Euclidean (`ℓ₂`) norm `Real.sqrt (∑ j, v j ^ 2)` of `v : κ → ℝ`. -/
@[expose] noncomputable def l2Norm (v : κ → ℝ) : ℝ :=
  Real.sqrt (l2NormSq v)

/-- Coordinate restriction `v_S` zeroing all coordinates outside `S : Finset κ`. -/
@[expose] def restrict [DecidableEq κ] (S : Finset κ) (v : κ → ℝ) : κ → ℝ :=
  fun j => if j ∈ S then v j else 0

/-- Nonnegativity of the `ℓ₁` norm. -/
theorem l1Norm_nonneg (v : κ → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- A vector has zero `ℓ₁` norm iff it is identically zero. -/
theorem l1Norm_eq_zero {v : κ → ℝ} : l1Norm v = 0 ↔ v = 0 := by
  simp only [l1Norm, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (v j)),
    Finset.mem_univ, true_implies, abs_eq_zero, funext_iff, Pi.zero_apply]

/-- Nonnegativity of the squared `ℓ₂` norm. -/
theorem l2NormSq_nonneg (v : κ → ℝ) : 0 ≤ l2NormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A vector has zero squared `ℓ₂` norm iff it is identically zero. -/
theorem l2NormSq_eq_zero {v : κ → ℝ} : l2NormSq v = 0 ↔ v = 0 := by
  simp only [l2NormSq, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j)),
    Finset.mem_univ, true_implies, sq_eq_zero_iff, funext_iff, Pi.zero_apply]

/-- Nonnegativity of the Euclidean `ℓ₂` norm. -/
theorem l2Norm_nonneg (v : κ → ℝ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

/-- Squaring `l2Norm v` recovers `l2NormSq v`. -/
theorem l2Norm_sq (v : κ → ℝ) : l2Norm v ^ 2 = l2NormSq v :=
  Real.sq_sqrt (l2NormSq_nonneg v)

/-- A vector has zero `ℓ₂` norm iff it is identically zero. -/
theorem l2Norm_eq_zero {v : κ → ℝ} : l2Norm v = 0 ↔ v = 0 := by
  rw [l2Norm, Real.sqrt_eq_zero (l2NormSq_nonneg v), l2NormSq_eq_zero]

private theorem supportCard_add_le (u v : κ → ℝ) :
    supportCard (u + v) ≤ supportCard u + supportCard v := by
  classical
  have hsub : (Finset.univ.filter fun j => (u + v) j ≠ 0) ⊆
      (Finset.univ.filter fun j => u j ≠ 0) ∪ (Finset.univ.filter fun j => v j ≠ 0) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hj ⊢
    by_contra hnot
    simp only [not_or, not_not] at hnot
    exact hj (by rw [hnot.1, hnot.2, add_zero])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem supportCard_sub_le (u v : κ → ℝ) :
    supportCard (u - v) ≤ supportCard u + supportCard v := by
  rw [sub_eq_add_neg]
  refine (supportCard_add_le u (-v)).trans_eq ?_
  congr 1
  simp only [supportCard, Pi.neg_apply, neg_ne_zero]

private theorem l2NormSq_smul (c : ℝ) (v : κ → ℝ) :
    l2NormSq (c • v) = c ^ 2 * l2NormSq v := by
  simp only [l2NormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

private theorem l2Norm_smul (c : ℝ) (v : κ → ℝ) :
    l2Norm (c • v) = |c| * l2Norm v := by
  rw [l2Norm, l2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, l2Norm]

private theorem l2NormSq_add_sub_polarization (x y : κ → ℝ) :
    l2NormSq (x + y) - l2NormSq (x - y) = 4 * (x ⬝ᵥ y) := by
  simp only [l2NormSq, dotProduct, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem l2Norm_add_le (u v : κ → ℝ) : l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  have hcs : (∑ j, u j * v j) ≤ l2Norm u * l2Norm v := by
    have hsq : (∑ j, u j * v j) ^ 2 ≤ l2NormSq u * l2NormSq v :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    calc ∑ j, u j * v j
        ≤ |∑ j, u j * v j| := le_abs_self _
      _ = Real.sqrt ((∑ j, u j * v j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (l2NormSq u * l2NormSq v) := Real.sqrt_le_sqrt hsq
      _ = l2Norm u * l2Norm v := Real.sqrt_mul (l2NormSq_nonneg u) _
  have hsq_le : l2Norm (u + v) ^ 2 ≤ (l2Norm u + l2Norm v) ^ 2 := by
    rw [l2Norm_sq]
    have hexp : l2NormSq (u + v) = l2NormSq u + 2 * (∑ j, u j * v j) + l2NormSq v := by
      simp only [l2NormSq, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, add_sq, l2Norm_sq, l2Norm_sq]
    linarith
  nlinarith [l2Norm_nonneg (u + v), l2Norm_nonneg u, l2Norm_nonneg v]

private theorem l2Norm_sum_le {α : Type*} (s : Finset α) (f : α → κ → ℝ) :
    l2Norm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, l2Norm (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [l2Norm, l2NormSq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l2Norm_add_le _ _).trans (add_le_add (le_refl _) ih)

end Norms

section Restrict

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem supportCard_restrict_le (S : Finset κ) (v : κ → ℝ) :
    supportCard (restrict S v) ≤ S.card := by
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  by_cases hmem : j ∈ S
  · exact hmem
  · exact absurd (by simp [restrict, hmem]) hj

private theorem l2NormSq_add_eq_of_disjoint {I J : Finset κ} (hdisj : Disjoint I J)
    (u v : κ → ℝ) :
    l2NormSq (restrict I u + restrict J v) = l2NormSq (restrict I u) + l2NormSq (restrict J v) := by
  simp only [l2NormSq, Pi.add_apply, restrict, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hI : j ∈ I <;> by_cases hJ : j ∈ J
  · exact absurd (Finset.disjoint_left.mp hdisj hI hJ) id
  · simp [hI, hJ]
  · simp [hI, hJ]
  · simp [hI, hJ]

private theorem l2NormSq_sub_eq_of_disjoint {I J : Finset κ} (hdisj : Disjoint I J)
    (u v : κ → ℝ) :
    l2NormSq (restrict I u - restrict J v) = l2NormSq (restrict I u) + l2NormSq (restrict J v) := by
  rw [sub_eq_add_neg]
  have hneg : -restrict J v = restrict J (-v) := by
    ext j
    simp only [Pi.neg_apply, restrict]
    split_ifs <;> simp
  rw [hneg, l2NormSq_add_eq_of_disjoint hdisj]
  simp only [l2NormSq, restrict, Pi.neg_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

omit [Fintype κ] in
private theorem restrict_union {A B : Finset κ} (hdisj : Disjoint A B) (v : κ → ℝ) :
    restrict (A ∪ B) v = restrict A v + restrict B v := by
  ext j
  simp only [restrict, Finset.mem_union, Pi.add_apply]
  by_cases hA : j ∈ A <;> by_cases hB : j ∈ B
  · exact absurd (Finset.disjoint_left.mp hdisj hA hB) id
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

private theorem l1Norm_restrict_le_sqrt_card_mul_l2Norm (S : Finset κ) (v : κ → ℝ) :
    l1Norm (restrict S v) ≤ Real.sqrt S.card * l2Norm (restrict S v) := by
  have hsum : l1Norm (restrict S v) = ∑ j ∈ S, |v j| * (1 : ℝ) := by
    simp only [l1Norm, restrict, mul_one]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hj]]
    exact Finset.sum_congr rfl fun j hj => by simp [hj]
  have hsq_r : l2NormSq (restrict S v) = ∑ j ∈ S, |v j| ^ 2 := by
    simp only [l2NormSq, restrict]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hj]]
    exact Finset.sum_congr rfl fun j hj => by simp [hj, sq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun j => |v j|) (fun _ => (1 : ℝ))
  rw [← hsum, ← hsq_r] at hcs
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  calc l1Norm (restrict S v)
      = Real.sqrt (l1Norm (restrict S v) ^ 2) := (Real.sqrt_sq (l1Norm_nonneg _)).symm
    _ ≤ Real.sqrt (l2NormSq (restrict S v) * (S.card : ℝ)) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt S.card * l2Norm (restrict S v) := by
        rw [mul_comm, Real.sqrt_mul (Nat.cast_nonneg _), l2Norm]

end Restrict

/-! ### Definition 23.5 and exact `ℓ₀` recovery (Theorem 23.6) -/

section RIP

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Restricted Isometry Property** ([ShalevShwartzBenDavid2014, Definition 23.5, p. 331]):
`W` is `(ε, s)`-RIP when `(1 - ε) ‖u‖₂² ≤ ‖W u‖₂² ≤ (1 + ε) ‖u‖₂²` for every `u` with at most `s`
nonzero coordinates. -/
@[expose] def IsRIP (W : Matrix ι κ ℝ) (ε : ℝ) (s : ℕ) : Prop :=
  ∀ u : κ → ℝ, supportCard u ≤ s →
    (1 - ε) * l2NormSq u ≤ l2NormSq (W *ᵥ u) ∧ l2NormSq (W *ᵥ u) ≤ (1 + ε) * l2NormSq u

/-- Monotonicity of `IsRIP` in the sparsity level `s`. -/
theorem IsRIP.mono {W : Matrix ι κ ℝ} {ε : ℝ} {s' s : ℕ}
    (hrip : IsRIP W ε s) (hs : s' ≤ s) : IsRIP W ε s' :=
  fun u hu => hrip u (hu.trans hs)

/-- Monotonicity of `IsRIP` in the distortion parameter `ε`. -/
theorem IsRIP.mono_eps {W : Matrix ι κ ℝ} {ε ε' : ℝ} {s : ℕ}
    (hrip : IsRIP W ε s) (hε : ε ≤ ε') : IsRIP W ε' s := fun u hu =>
  let ⟨hlo, hhi⟩ := hrip u hu
  have hu0 := l2NormSq_nonneg u
  ⟨(mul_le_mul_of_nonneg_right (by linarith) hu0).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hu0)⟩

/-- **Exact `ℓ₀` sparse recovery** ([ShalevShwartzBenDavid2014, Theorem 23.6, p. 331]): if `W`
satisfies `(ε, 2 * s)`-RIP with `ε < 1`, then any two `s`-sparse vectors with identical
measurements `W *ᵥ x' = W *ᵥ x` are equal. -/
theorem eq_of_isRIP_l0 {W : Matrix ι κ ℝ} {ε : ℝ} {s : ℕ}
    (hrip : IsRIP W ε (2 * s)) (hε : ε < 1) {x x' : κ → ℝ}
    (hx : supportCard x ≤ s) (hx' : supportCard x' ≤ s) (hW : W *ᵥ x' = W *ᵥ x) :
    x' = x := by
  have hsupp : supportCard (x' - x) ≤ 2 * s :=
    (supportCard_sub_le x' x).trans (by omega)
  have hmul : W *ᵥ (x' - x) = 0 := by rw [Matrix.mulVec_sub, hW, sub_self]
  have hlo := (hrip (x' - x) hsupp).1
  rw [hmul, show l2NormSq (0 : ι → ℝ) = 0 by simp [l2NormSq]] at hlo
  have hzero : l2NormSq (x' - x) = 0 := by
    have hnn := l2NormSq_nonneg (x' - x)
    have : 0 < 1 - ε := by linarith
    nlinarith
  exact sub_eq_zero.mp (l2NormSq_eq_zero.mp hzero)

end RIP

/-! ### Disjoint near-orthogonality (Lemma 23.10) -/

section DisjointOrthogonality

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

private theorem inner_le_of_isRIP_disjoint {W : Matrix ι κ ℝ} {ε : ℝ} {s : ℕ}
    (hrip : IsRIP W ε (2 * s)) {I J : Finset κ} (hdisj : Disjoint I J)
    (hI : I.card ≤ s) (hJ : J.card ≤ s) (u v : κ → ℝ) :
    (W *ᵥ restrict I u) ⬝ᵥ (W *ᵥ restrict J v) ≤
      ε * l2Norm (restrict I u) * l2Norm (restrict J v) := by
  by_cases hu : l2Norm (restrict I u) = 0
  · have hru : restrict I u = 0 := l2Norm_eq_zero.mp hu
    rw [hu, hru, Matrix.mulVec_zero, zero_dotProduct, mul_zero, zero_mul]
  by_cases hv : l2Norm (restrict J v) = 0
  · have hrv : restrict J v = 0 := l2Norm_eq_zero.mp hv
    rw [hv, hrv, Matrix.mulVec_zero, dotProduct_zero, mul_zero]
  have hu_pos : 0 < l2Norm (restrict I u) := lt_of_le_of_ne (l2Norm_nonneg _) (Ne.symm hu)
  have hv_pos : 0 < l2Norm (restrict J v) := lt_of_le_of_ne (l2Norm_nonneg _) (Ne.symm hv)
  let x : κ → ℝ := (l2Norm (restrict I u))⁻¹ • restrict I u
  let y : κ → ℝ := (l2Norm (restrict J v))⁻¹ • restrict J v
  have hx_eq : x = restrict I ((l2Norm (restrict I u))⁻¹ • u) := by
    ext j; simp only [x, restrict, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  have hy_eq : y = restrict J ((l2Norm (restrict J v))⁻¹ • v) := by
    ext j; simp only [y, restrict, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  have hx_norm : l2NormSq x = 1 := by
    rw [← l2Norm_sq, l2Norm_smul, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu, one_pow]
  have hy_norm : l2NormSq y = 1 := by
    rw [← l2Norm_sq, l2Norm_smul, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv, one_pow]
  have hadd_norm : l2NormSq (x + y) = 2 := by
    rw [hx_eq, hy_eq, l2NormSq_add_eq_of_disjoint hdisj, ← hx_eq, ← hy_eq, hx_norm, hy_norm]
    norm_num
  have hsub_norm : l2NormSq (x - y) = 2 := by
    rw [hx_eq, hy_eq, l2NormSq_sub_eq_of_disjoint hdisj, ← hx_eq, ← hy_eq, hx_norm, hy_norm]
    norm_num
  have hsupp_x : supportCard x ≤ s := by
    rw [hx_eq]; exact (supportCard_restrict_le _ _).trans hI
  have hsupp_y : supportCard y ≤ s := by
    rw [hy_eq]; exact (supportCard_restrict_le _ _).trans hJ
  have hhi := (hrip (x + y) ((supportCard_add_le x y).trans (by omega))).2
  have hlo := (hrip (x - y) ((supportCard_sub_le x y).trans (by omega))).1
  rw [Matrix.mulVec_add, hadd_norm] at hhi
  rw [Matrix.mulVec_sub, hsub_norm] at hlo
  have hdot_unit : (W *ᵥ x) ⬝ᵥ (W *ᵥ y) ≤ ε := by
    have hpol := l2NormSq_add_sub_polarization (W *ᵥ x) (W *ᵥ y)
    linarith
  have hscaled : (W *ᵥ restrict I u) ⬝ᵥ (W *ᵥ restrict J v) =
      (l2Norm (restrict I u) * l2Norm (restrict J v)) * ((W *ᵥ x) ⬝ᵥ (W *ᵥ y)) := by
    simp only [x, y, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp [hu, hv]
  rw [hscaled]
  nlinarith [mul_pos hu_pos hv_pos]

/-- **Near-orthogonality of disjoint supports** ([ShalevShwartzBenDavid2014, Lemma 23.10, §23.3.1,
p. 333]): if `W` is `(ε, 2 * s)`-RIP and `I, J : Finset κ` are disjoint with `I.card ≤ s` and
`J.card ≤ s`, then
`|(W *ᵥ restrict I u) ⬝ᵥ (W *ᵥ restrict J v)|` is at most
`ε * l2Norm (restrict I u) * l2Norm (restrict J v)`. -/
theorem abs_inner_le_of_isRIP_disjoint {W : Matrix ι κ ℝ} {ε : ℝ} {s : ℕ}
    (hrip : IsRIP W ε (2 * s)) {I J : Finset κ} (hdisj : Disjoint I J)
    (hI : I.card ≤ s) (hJ : J.card ≤ s) (u v : κ → ℝ) :
    |(W *ᵥ restrict I u) ⬝ᵥ (W *ᵥ restrict J v)| ≤
      ε * l2Norm (restrict I u) * l2Norm (restrict J v) := by
  refine abs_le.mpr ⟨?_, inner_le_of_isRIP_disjoint hrip hdisj hI hJ u v⟩
  have hneg := inner_le_of_isRIP_disjoint hrip hdisj hI hJ u (-v)
  have hrv : restrict J (-v) = -restrict J v := by
    ext j; simp only [restrict, Pi.neg_apply]; split_ifs <;> simp
  have hnorm_neg : l2Norm (-restrict J v) = l2Norm (restrict J v) := by
    rw [← neg_one_smul ℝ (restrict J v), l2Norm_smul, abs_neg, abs_one, one_mul]
  rw [hrv, Matrix.mulVec_neg, dotProduct_neg, hnorm_neg] at hneg
  linarith

end DisjointOrthogonality

/-! ### Shell-partition helpers and `ℓ₁` recovery (Theorems 23.7 and 23.8) -/

section L1Recovery

private theorem mulVec_sum {ι κ α : Type*} [Fintype κ] (W : Matrix ι κ ℝ)
    (s : Finset α) (f : α → κ → ℝ) :
    W *ᵥ (∑ a ∈ s, f a) = ∑ a ∈ s, W *ᵥ f a := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.mulVec_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]

private theorem l1Norm_cone_of_l1Norm_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (I₀ : Finset κ) {x x' : κ → ℝ} (hl1 : l1Norm x' ≤ l1Norm x) :
    l1Norm (restrict (Finset.univ \ I₀) (x' - x)) ≤
      l1Norm (restrict I₀ (x' - x)) + 2 * l1Norm (x - restrict I₀ x) := by
  let u := x' - x
  let rem := Finset.univ \ I₀
  have hsplit (f : κ → ℝ) : l1Norm f = l1Norm (restrict I₀ f) + l1Norm (restrict rem f) := by
    simp only [l1Norm, restrict]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ I₀
    · have hjr : j ∉ rem := by simp [rem, hj]
      simp [hj, hjr]
    · have hjr : j ∈ rem := by simp [rem, hj]
      simp [hj, hjr]
  have h1 : l1Norm (restrict I₀ x) - l1Norm (restrict I₀ u) ≤ l1Norm (restrict I₀ x') := by
    simp only [l1Norm, restrict, sub_le_iff_le_add, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · have : x j = x' j - u j := by simp [u]
      simpa [this] using abs_sub (x' j) (u j)
    · norm_num
  have h2 : l1Norm (restrict rem u) - l1Norm (restrict rem x) ≤ l1Norm (restrict rem x') := by
    simp only [l1Norm, restrict, sub_le_iff_le_add, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · have : u j = x' j - x j := rfl
      simpa [this] using abs_sub (x' j) (x j)
    · norm_num
  have hxr : x - restrict I₀ x = restrict rem x := by
    ext j
    simp only [Pi.sub_apply, restrict]
    by_cases hj : j ∈ I₀ <;> simp [rem, hj]
  rw [hsplit x] at hl1
  rw [hsplit x'] at hl1
  rw [hxr]
  linarith

private noncomputable def shellList {κ : Type*} [Fintype κ] [DecidableEq κ] (u : κ → ℝ)
    (I₀ : Finset κ) : List κ :=
  (Finset.univ \ I₀).toList.mergeSort (fun a b => decide (|u b| ≤ |u a|))

private noncomputable def shellBlock {κ : Type*} [Fintype κ] [DecidableEq κ] (s : ℕ)
    (u : κ → ℝ) (I₀ : Finset κ) (m : ℕ) : Finset κ :=
  (((shellList u I₀).drop (m * s)).take s).toFinset

private noncomputable def shellCount {κ : Type*} [Fintype κ] [DecidableEq κ] (s : ℕ) (u : κ → ℝ)
    (I₀ : Finset κ) : ℕ :=
  (shellList u I₀).length / s + 1

private theorem shellList_perm {κ : Type*} [Fintype κ] [DecidableEq κ] (u : κ → ℝ)
    (I₀ : Finset κ) : (shellList u I₀).Perm (Finset.univ \ I₀).toList :=
  List.mergeSort_perm _ _

private theorem shellList_nodup {κ : Type*} [Fintype κ] [DecidableEq κ] (u : κ → ℝ)
    (I₀ : Finset κ) : (shellList u I₀).Nodup :=
  (shellList_perm u I₀).nodup_iff.mpr (Finset.univ \ I₀).nodup_toList

private theorem shellBlocks_partition {κ : Type*} [DecidableEq κ] {s : ℕ} (hs : 0 < s)
    (L : List κ) (hnd : L.Nodup) :
    let B : ℕ → Finset κ := fun m => ((L.drop (m * s)).take s).toFinset
    let k := L.length / s + 1
    (∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (B m₁) (B m₂)) ∧
      Finset.biUnion (Finset.range k) B = L.toFinset := by
  intro B k
  have hmem (m : ℕ) (x : κ) : x ∈ B m ↔ ∃ i < s, L[m * s + i]? = some x := by
    simp only [B, List.mem_toFinset, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have his : i < s := lt_of_lt_of_le hi (List.length_take_le _ _)
      have hlen : m * s + i < L.length := by
        simp only [List.length_take, List.length_drop, Nat.lt_min] at hi; omega
      refine ⟨i, his, ?_⟩
      rw [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem hlen]
    · rintro ⟨i, hi, heq⟩
      have hlen : m * s + i < L.length := (List.getElem?_eq_some_iff.mp heq).1
      have hi' : i < ((L.drop (m * s)).take s).length := by
        simp only [List.length_take, List.length_drop, Nat.lt_min]; omega
      refine ⟨i, hi', ?_⟩
      rw [List.getElem_take, List.getElem_drop]
      exact (List.getElem?_eq_some_iff.mp heq).2
  refine ⟨fun m₁ m₂ hne => Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_, ?_⟩
  · obtain ⟨i₁, hi₁, h1⟩ := (hmem m₁ x).mp hx₁
    obtain ⟨i₂, hi₂, h2⟩ := (hmem m₂ x).mp hx₂
    have hidx : m₁ * s + i₁ = m₂ * s + i₂ := by
      have hp₁ := List.getElem?_eq_some_iff.mp h1
      have hp₂ := List.getElem?_eq_some_iff.mp h2
      exact (List.Nodup.getElem_inj_iff hnd).mp (hp₁.2.trans hp₂.2.symm)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right s hlt; rw [Nat.succ_mul] at this; omega
    · have := Nat.mul_le_mul_right s hgt; rw [Nat.succ_mul] at this; omega
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨m, -, hx⟩
      obtain ⟨i, -, heq⟩ := (hmem m x).mp hx
      exact List.mem_of_getElem? heq
    · intro hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
      have hq_lt : idx / s < k := Nat.lt_succ_of_le (Nat.div_le_div_right hidx.le)
      refine ⟨idx / s, hq_lt, (hmem (idx / s) L[idx]).mpr ⟨idx % s, Nat.mod_lt idx hs, ?_⟩⟩
      rw [Nat.div_add_mod' idx s, List.getElem?_eq_getElem hidx]

private theorem shellBlocks_biUnion {κ : Type*} [Fintype κ] [DecidableEq κ] {s : ℕ}
    (hs : 0 < s) (u : κ → ℝ) (I₀ : Finset κ) :
    Finset.biUnion (Finset.range (shellCount s u I₀)) (shellBlock s u I₀) = Finset.univ \ I₀ := by
  have hunion :
      Finset.biUnion (Finset.range (shellCount s u I₀)) (shellBlock s u I₀) =
        (shellList u I₀).toFinset :=
    (shellBlocks_partition hs (shellList u I₀) (shellList_nodup u I₀)).2
  rw [hunion]
  ext x
  simp only [List.mem_toFinset, (shellList_perm u I₀).mem_iff, Finset.mem_toList]

private theorem shellBlocks_disjoint {κ : Type*} [Fintype κ] [DecidableEq κ] {s : ℕ}
    (hs : 0 < s) (u : κ → ℝ) (I₀ : Finset κ) {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (shellBlock s u I₀ m₁) (shellBlock s u I₀ m₂) :=
  (shellBlocks_partition hs (shellList u I₀) (shellList_nodup u I₀)).1 m₁ m₂ hne

private theorem shellBlocks_disjoint_I₀ {κ : Type*} [Fintype κ] [DecidableEq κ] {s : ℕ}
    (hs : 0 < s) (u : κ → ℝ) (I₀ : Finset κ) {m : ℕ} (hm : m ∈ Finset.range (shellCount s u I₀)) :
    Disjoint I₀ (shellBlock s u I₀ m) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ =>
    (Finset.mem_sdiff.mp (shellBlocks_biUnion hs u I₀ ▸ Finset.mem_biUnion.mpr ⟨m, hm, hx₂⟩)).2 hx₁

private theorem shellBlock_card_le {κ : Type*} [Fintype κ] [DecidableEq κ] (s : ℕ) (u : κ → ℝ)
    (I₀ : Finset κ) (m : ℕ) : (shellBlock s u I₀ m).card ≤ s :=
  (((shellList u I₀).drop (m * s)).take s).toFinset_card_le.trans (List.length_take_le _ _)

private theorem shellBlocks_step_l2Norm_le {κ : Type*} [Fintype κ] [DecidableEq κ] {s : ℕ}
    (hs : 0 < s) (u : κ → ℝ) (I₀ : Finset κ) (p : ℕ) :
    l2Norm (restrict (shellBlock s u I₀ (p + 1)) u) ≤
      l1Norm (restrict (shellBlock s u I₀ p) u) / Real.sqrt s := by
  by_cases hne : (shellBlock s u I₀ (p + 1)).Nonempty
  · obtain ⟨b₀, hb₀⟩ := hne
    have hlen_gt : (p + 1) * s < (shellList u I₀).length := by
      obtain ⟨j, hj_len, -⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hb₀)
      simp only [List.length_take, List.length_drop, Nat.lt_min] at hj_len
      omega
    have hnd : (shellList u I₀).Nodup := shellList_nodup u I₀
    have hsorted : (shellList u I₀).Pairwise (fun a b => |u b| ≤ |u a|) := by
      simpa only [shellList, decide_eq_true_eq] using
        List.pairwise_mergeSort (le := fun a b => decide (|u b| ≤ |u a|))
          (fun _ _ _ h₁ h₂ => decide_eq_true ((decide_eq_true_eq.mp h₂).trans
            (decide_eq_true_eq.mp h₁)))
          (fun _ _ => Bool.or_eq_true _ _ |>.mpr (by
            simpa only [decide_eq_true_eq] using le_total _ _))
          (Finset.univ \ I₀).toList
    have hlen_Bp : (((shellList u I₀).drop (p * s)).take s).length = s := by
      rw [List.length_take, List.length_drop]
      have hle : (p + 1) * s ≤ (shellList u I₀).length := hlen_gt.le
      rw [Nat.succ_mul] at hle
      exact Nat.min_eq_left (by omega)
    have hcard_Bp : (shellBlock s u I₀ p).card = s := by
      have hsub_nd : (((shellList u I₀).drop (p * s)).take s).Nodup :=
        (hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
      simpa only [shellBlock, List.toFinset_card_of_nodup hsub_nd] using hlen_Bp
    have hpair (a b : κ) (ha : a ∈ shellBlock s u I₀ p)
        (hb : b ∈ shellBlock s u I₀ (p + 1)) : |u b| ≤ |u a| := by
      obtain ⟨i, hi_len, ha_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
      obtain ⟨j, hj_len, hb_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hb)
      have hi_len' : p * s + i < (shellList u I₀).length := by
        simp only [List.length_take, List.length_drop, Nat.lt_min] at hi_len; omega
      have hj_len' : (p + 1) * s + j < (shellList u I₀).length := by
        simp only [List.length_take, List.length_drop, Nat.lt_min] at hj_len; omega
      rw [List.getElem_take, List.getElem_drop] at ha_eq hb_eq
      rw [← ha_eq, ← hb_eq]
      refine (List.pairwise_iff_getElem.mp hsorted) (p * s + i) ((p + 1) * s + j)
        hi_len' hj_len' ?_
      rw [Nat.succ_mul]; omega
    have hentry (b : κ) (hb : b ∈ shellBlock s u I₀ (p + 1)) :
        |u b| ≤ l1Norm (restrict (shellBlock s u I₀ p) u) / s := by
      have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
      rw [le_div_iff₀ hspos]
      calc |u b| * (s : ℝ)
          = |u b| * ((shellBlock s u I₀ p).card : ℝ) := by rw [hcard_Bp]
        _ = ∑ _a ∈ shellBlock s u I₀ p, |u b| := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ shellBlock s u I₀ p, |u a| := Finset.sum_le_sum fun a ha => hpair a b ha hb
        _ = l1Norm (restrict (shellBlock s u I₀ p) u) := by
            simp only [l1Norm, restrict]
            rw [← Finset.sum_subset (Finset.subset_univ (shellBlock s u I₀ p))
              fun j _ hj => by simp [hj]]
            exact Finset.sum_congr rfl fun j hj => by simp [hj]
    have hcard_le : (shellBlock s u I₀ (p + 1)).card ≤ s := shellBlock_card_le s u I₀ (p + 1)
    have hsq_le : l2NormSq (restrict (shellBlock s u I₀ (p + 1)) u) ≤
        l1Norm (restrict (shellBlock s u I₀ p) u) ^ 2 / s := by
      have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
      calc l2NormSq (restrict (shellBlock s u I₀ (p + 1)) u)
          = ∑ j ∈ shellBlock s u I₀ (p + 1), |u j| ^ 2 := by
              simp only [l2NormSq, restrict]
              rw [← Finset.sum_subset (Finset.subset_univ (shellBlock s u I₀ (p + 1)))
                fun j _ hj => by simp [hj]]
              exact Finset.sum_congr rfl fun j hj => by simp [hj, sq_abs]
        _ ≤ ∑ _j ∈ shellBlock s u I₀ (p + 1),
              (l1Norm (restrict (shellBlock s u I₀ p) u) / s) ^ 2 :=
              Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (abs_nonneg _) (hentry j hj) 2
        _ = ((shellBlock s u I₀ (p + 1)).card : ℝ) *
              (l1Norm (restrict (shellBlock s u I₀ p) u) / s) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (s : ℝ) * (l1Norm (restrict (shellBlock s u I₀ p) u) / s) ^ 2 := by gcongr
        _ = l1Norm (restrict (shellBlock s u I₀ p) u) ^ 2 / s := by field_simp [hspos.ne']
    calc l2Norm (restrict (shellBlock s u I₀ (p + 1)) u)
        = Real.sqrt (l2NormSq (restrict (shellBlock s u I₀ (p + 1)) u)) := rfl
      _ ≤ Real.sqrt (l1Norm (restrict (shellBlock s u I₀ p) u) ^ 2 / s) := Real.sqrt_le_sqrt hsq_le
      _ = l1Norm (restrict (shellBlock s u I₀ p) u) / Real.sqrt s := by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (l1Norm_nonneg _)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    have hzero : restrict (∅ : Finset κ) u = 0 := by ext; simp [restrict]
    rw [hzero, l2Norm_eq_zero.mpr rfl]
    exact div_nonneg (l1Norm_nonneg _) (Real.sqrt_nonneg _)

private theorem shellBlocks_tail_l2Norm_sum_le {κ : Type*} [Fintype κ] [DecidableEq κ] {s : ℕ}
    (hs : 0 < s) (u : κ → ℝ) (I₀ : Finset κ) :
    ∑ m ∈ Finset.Ico 1 (shellCount s u I₀), l2Norm (restrict (shellBlock s u I₀ m) u) ≤
      l1Norm (restrict (Finset.univ \ I₀) u) / Real.sqrt s := by
  have hdisj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (shellBlock s u I₀ m₁) (shellBlock s u I₀ m₂) :=
    fun _ _ hne => shellBlocks_disjoint hs u I₀ hne
  have hset :
      Finset.biUnion (Finset.range (shellCount s u I₀)) (shellBlock s u I₀) = Finset.univ \ I₀ :=
    shellBlocks_biUnion hs u I₀
  have hsum_ico :
      ∑ m ∈ Finset.Ico 1 (shellCount s u I₀), l2Norm (restrict (shellBlock s u I₀ m) u) =
        ∑ p ∈ Finset.range (shellCount s u I₀ - 1),
          l2Norm (restrict (shellBlock s u I₀ (p + 1)) u) := by
    calc ∑ m ∈ Finset.Ico 1 (shellCount s u I₀), l2Norm (restrict (shellBlock s u I₀ m) u)
        = ∑ m ∈ Finset.Ico (0 + 1) (shellCount s u I₀ - 1 + 1),
            l2Norm (restrict (shellBlock s u I₀ m) u) := by
            simp only [shellCount, zero_add, Nat.add_sub_cancel]
      _ = ∑ p ∈ Finset.Ico 0 (shellCount s u I₀ - 1),
            l2Norm (restrict (shellBlock s u I₀ (1 + p)) u) :=
            (Finset.sum_Ico_add (fun m => l2Norm (restrict (shellBlock s u I₀ m) u)) 0
              (shellCount s u I₀ - 1) 1).symm
      _ = ∑ p ∈ Finset.range (shellCount s u I₀ - 1),
            l2Norm (restrict (shellBlock s u I₀ (p + 1)) u) := by
            rw [Finset.range_eq_Ico]
            exact Finset.sum_congr rfl fun p _ => by rw [add_comm 1 p]
  have hl1_part :
      ∑ p ∈ Finset.range (shellCount s u I₀), l1Norm (restrict (shellBlock s u I₀ p) u) =
        l1Norm (restrict (Finset.univ \ I₀) u) := by
    simp only [l1Norm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ Finset.univ \ I₀
    · obtain ⟨p₀, hp₀, hjp₀⟩ := Finset.mem_biUnion.mp (hset ▸ hj)
      have huniq : ∀ p ∈ Finset.range (shellCount s u I₀),
          |restrict (shellBlock s u I₀ p) u j| = if p = p₀ then |u j| else 0 := fun p _ => by
        by_cases hp : p = p₀
        · subst hp; simp [restrict, hjp₀]
        · have hnot : j ∉ shellBlock s u I₀ p :=
            Finset.disjoint_left.mp (hdisj p p₀ hp) |> fun f h => f h hjp₀
          simp [restrict, hp, hnot]
      rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq' _ p₀, ite_eq_left hp₀,
        show |restrict (Finset.univ \ I₀) u j| = |u j| by simp [restrict, hj]]
    · have hnot : ∀ p ∈ Finset.range (shellCount s u I₀),
          |restrict (shellBlock s u I₀ p) u j| = 0 := fun p hp => by
        have : j ∉ shellBlock s u I₀ p := fun h => hj (hset ▸ Finset.mem_biUnion.mpr ⟨p, hp, h⟩)
        simp [restrict, this]
      rw [Finset.sum_eq_zero hnot]
      simp [restrict, hj]
  rw [hsum_ico]
  calc ∑ p ∈ Finset.range (shellCount s u I₀ - 1),
          l2Norm (restrict (shellBlock s u I₀ (p + 1)) u)
      ≤ ∑ p ∈ Finset.range (shellCount s u I₀ - 1),
          l1Norm (restrict (shellBlock s u I₀ p) u) / Real.sqrt s :=
          Finset.sum_le_sum fun p _ => shellBlocks_step_l2Norm_le hs u I₀ p
    _ = (∑ p ∈ Finset.range (shellCount s u I₀ - 1),
          l1Norm (restrict (shellBlock s u I₀ p) u)) / Real.sqrt s := by
          simp only [div_eq_mul_inv]
          rw [← Finset.sum_mul]
    _ ≤ (∑ p ∈ Finset.range (shellCount s u I₀),
          l1Norm (restrict (shellBlock s u I₀ p) u)) / Real.sqrt s :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ 1))
              fun _ _ _ => l1Norm_nonneg _)
            (Real.sqrt_nonneg _)
    _ = l1Norm (restrict (Finset.univ \ I₀) u) / Real.sqrt s := by rw [hl1_part]

private theorem shellBlocks_split_u {κ : Type*} [Fintype κ] [DecidableEq κ] {s : ℕ}
    (hs : 0 < s) (u : κ → ℝ) (I₀ : Finset κ) :
    u = restrict (I₀ ∪ shellBlock s u I₀ 0) u +
      ∑ m ∈ Finset.Ico 1 (shellCount s u I₀), restrict (shellBlock s u I₀ m) u := by
  have hdisjB : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (shellBlock s u I₀ m₁) (shellBlock s u I₀ m₂) :=
    fun _ _ hne => shellBlocks_disjoint hs u I₀ hne
  have hBset :
      Finset.biUnion (Finset.range (shellCount s u I₀)) (shellBlock s u I₀) = Finset.univ \ I₀ :=
    shellBlocks_biUnion hs u I₀
  ext j
  simp only [Pi.add_apply, Finset.sum_apply, restrict]
  by_cases hj₀ : j ∈ I₀
  · have hjB : ∀ m ∈ Finset.Ico 1 (shellCount s u I₀), j ∉ shellBlock s u I₀ m := fun m hm =>
      Finset.disjoint_left.mp
        (shellBlocks_disjoint_I₀ hs u I₀ (Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)) hj₀
    have hjun : j ∈ I₀ ∪ shellBlock s u I₀ 0 := Finset.mem_union_left _ hj₀
    rw [Finset.sum_eq_zero fun m hm => by simp only [hjB m hm, ↓reduceIte]]
    simp only [hjun, ↓reduceIte, add_zero]
  · have hjrem : j ∈ Finset.univ \ I₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj₀⟩
    obtain ⟨m₀, hm₀, hjm₀⟩ := Finset.mem_biUnion.mp (hBset ▸ hjrem)
    rcases Nat.eq_zero_or_pos m₀ with rfl | hm₀_pos
    · have hjB : ∀ m ∈ Finset.Ico 1 (shellCount s u I₀), j ∉ shellBlock s u I₀ m := fun m hm =>
        Finset.disjoint_left.mp (hdisjB m 0 (by have := (Finset.mem_Ico.mp hm).1; omega)) |>
          fun f h => f h hjm₀
      have hjun : j ∈ I₀ ∪ shellBlock s u I₀ 0 := Finset.mem_union_right _ hjm₀
      rw [Finset.sum_eq_zero fun m hm => by simp only [hjB m hm, ↓reduceIte]]
      simp only [hjun, ↓reduceIte, add_zero]
    · have hjnot0 : j ∉ shellBlock s u I₀ 0 :=
        Finset.disjoint_left.mp (hdisjB 0 m₀ hm₀_pos.ne) |> fun f h => f h hjm₀
      have hm₀_ico : m₀ ∈ Finset.Ico 1 (shellCount s u I₀) :=
        Finset.mem_Ico.mpr ⟨hm₀_pos, Finset.mem_range.mp hm₀⟩
      have huniq : ∀ m ∈ Finset.Ico 1 (shellCount s u I₀),
          (if j ∈ shellBlock s u I₀ m then u j else 0) = if m = m₀ then u j else 0 := fun m _ => by
        by_cases hm : m = m₀
        · subst hm; simp only [hjm₀, ↓reduceIte]
        · have hnot : j ∉ shellBlock s u I₀ m :=
            Finset.disjoint_left.mp (hdisjB m m₀ hm) |> fun f h => f h hjm₀
          simp only [hnot, hm, ↓reduceIte]
      have hjnotun : j ∉ I₀ ∪ shellBlock s u I₀ 0 := by
        simp only [Finset.mem_union, hj₀, hjnot0, or_self, not_false_eq_true]
      simp only [hjnotun, ↓reduceIte, zero_add]
      rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq' _ m₀]
      simp only [hm₀_ico, ↓reduceIte]

private theorem l2Norm_top_le_of_mulVec_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι κ ℝ} {ε : ℝ} {s : ℕ} (hs : 0 < s) (hrip : IsRIP W ε (2 * s)) (hε0 : 0 ≤ ε)
    (I₀ : Finset κ) (hI₀ : I₀.card ≤ s) {u : κ → ℝ} (huW : W *ᵥ u = 0) :
    (1 - ε) * l2Norm (restrict (I₀ ∪ shellBlock s u I₀ 0) u) ≤
      Real.sqrt 2 * ε *
        ∑ m ∈ Finset.Ico 1 (shellCount s u I₀), l2Norm (restrict (shellBlock s u I₀ m) u) := by
  have hdisjB : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (shellBlock s u I₀ m₁) (shellBlock s u I₀ m₂) :=
    fun _ _ hne => shellBlocks_disjoint hs u I₀ hne
  have hdisj₀ : Disjoint I₀ (shellBlock s u I₀ 0) :=
    shellBlocks_disjoint_I₀ hs u I₀ (Finset.mem_range.mpr (Nat.succ_pos _))
  have hcardB : ∀ m, (shellBlock s u I₀ m).card ≤ s := shellBlock_card_le s u I₀
  have hItop_card : (I₀ ∪ shellBlock s u I₀ 0).card ≤ 2 * s :=
    (Finset.card_union_le _ _).trans (by have := hcardB 0; omega)
  have hu_split := shellBlocks_split_u hs u I₀
  have hmul_top : W *ᵥ restrict (I₀ ∪ shellBlock s u I₀ 0) u =
      - ∑ m ∈ Finset.Ico 1 (shellCount s u I₀), W *ᵥ restrict (shellBlock s u I₀ m) u := by
    have h0 : W *ᵥ u = 0 := huW
    rw [hu_split, Matrix.mulVec_add, mulVec_sum] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hrip_lo := (hrip (restrict (I₀ ∪ shellBlock s u I₀ 0) u)
    ((supportCard_restrict_le _ _).trans hItop_card)).1
  have hcs_top : l2Norm (restrict I₀ u) + l2Norm (restrict (shellBlock s u I₀ 0) u) ≤
      Real.sqrt 2 * l2Norm (restrict (I₀ ∪ shellBlock s u I₀ 0) u) := by
    have h1 : (l2Norm (restrict I₀ u) + l2Norm (restrict (shellBlock s u I₀ 0) u)) ^ 2 ≤
        2 * l2Norm (restrict (I₀ ∪ shellBlock s u I₀ 0) u) ^ 2 := by
      rw [l2Norm_sq, restrict_union hdisj₀ u, l2NormSq_add_eq_of_disjoint hdisj₀, ← l2Norm_sq,
        ← l2Norm_sq]
      nlinarith [sq_nonneg (l2Norm (restrict I₀ u) - l2Norm (restrict (shellBlock s u I₀ 0) u))]
    calc l2Norm (restrict I₀ u) + l2Norm (restrict (shellBlock s u I₀ 0) u)
        ≤ Real.sqrt (2 * l2Norm (restrict (I₀ ∪ shellBlock s u I₀ 0) u) ^ 2) :=
            Real.le_sqrt_of_sq_le h1
      _ = Real.sqrt 2 * l2Norm (restrict (I₀ ∪ shellBlock s u I₀ 0) u) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (l2Norm_nonneg _)]
  have hdot_le : l2NormSq (W *ᵥ restrict (I₀ ∪ shellBlock s u I₀ 0) u) ≤
      (Real.sqrt 2 * ε *
        ∑ m ∈ Finset.Ico 1 (shellCount s u I₀), l2Norm (restrict (shellBlock s u I₀ m) u)) *
        l2Norm (restrict (I₀ ∪ shellBlock s u I₀ 0) u) := by
    have hself : l2NormSq (W *ᵥ restrict (I₀ ∪ shellBlock s u I₀ 0) u) =
        (W *ᵥ restrict (I₀ ∪ shellBlock s u I₀ 0) u) ⬝ᵥ
          (W *ᵥ restrict (I₀ ∪ shellBlock s u I₀ 0) u) := by
      simp only [l2NormSq, dotProduct, sq]
    calc l2NormSq (W *ᵥ restrict (I₀ ∪ shellBlock s u I₀ 0) u)
        = (W *ᵥ restrict (I₀ ∪ shellBlock s u I₀ 0) u) ⬝ᵥ
            (- ∑ m ∈ Finset.Ico 1 (shellCount s u I₀), W *ᵥ restrict (shellBlock s u I₀ m) u) := by
            rw [hself, hmul_top]
      _ = ∑ m ∈ Finset.Ico 1 (shellCount s u I₀),
            -((W *ᵥ restrict (I₀ ∪ shellBlock s u I₀ 0) u) ⬝ᵥ
              (W *ᵥ restrict (shellBlock s u I₀ m) u)) := by
            rw [dotProduct_neg, dotProduct_sum, ← Finset.sum_neg_distrib]
      _ ≤ ∑ m ∈ Finset.Ico 1 (shellCount s u I₀),
            |(W *ᵥ restrict (I₀ ∪ shellBlock s u I₀ 0) u) ⬝ᵥ
              (W *ᵥ restrict (shellBlock s u I₀ m) u)| :=
            Finset.sum_le_sum fun _ _ => neg_le_abs _
      _ ≤ ∑ m ∈ Finset.Ico 1 (shellCount s u I₀),
            (ε * (l2Norm (restrict I₀ u) + l2Norm (restrict (shellBlock s u I₀ 0) u))) *
              l2Norm (restrict (shellBlock s u I₀ m) u) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hdisj_Im := shellBlocks_disjoint_I₀ hs u I₀
              (Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
            have hdisj_0m := hdisjB 0 m (by have := (Finset.mem_Ico.mp hm).1; omega)
            rw [restrict_union hdisj₀ u, Matrix.mulVec_add, add_dotProduct]
            have h1 := abs_inner_le_of_isRIP_disjoint hrip hdisj_Im hI₀ (hcardB m) u u
            have h2 := abs_inner_le_of_isRIP_disjoint hrip hdisj_0m (hcardB 0) (hcardB m) u u
            calc |(W *ᵥ restrict I₀ u) ⬝ᵥ (W *ᵥ restrict (shellBlock s u I₀ m) u) +
                    (W *ᵥ restrict (shellBlock s u I₀ 0) u) ⬝ᵥ
                      (W *ᵥ restrict (shellBlock s u I₀ m) u)|
                ≤ |(W *ᵥ restrict I₀ u) ⬝ᵥ (W *ᵥ restrict (shellBlock s u I₀ m) u)| +
                    |(W *ᵥ restrict (shellBlock s u I₀ 0) u) ⬝ᵥ
                      (W *ᵥ restrict (shellBlock s u I₀ m) u)| := abs_add_le _ _
              _ ≤ ε * l2Norm (restrict I₀ u) * l2Norm (restrict (shellBlock s u I₀ m) u) +
                    ε * l2Norm (restrict (shellBlock s u I₀ 0) u) *
                      l2Norm (restrict (shellBlock s u I₀ m) u) := add_le_add h1 h2
              _ = _ := by ring
      _ = ε * (l2Norm (restrict I₀ u) + l2Norm (restrict (shellBlock s u I₀ 0) u)) *
            ∑ m ∈ Finset.Ico 1 (shellCount s u I₀), l2Norm (restrict (shellBlock s u I₀ m) u) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ε * (Real.sqrt 2 * l2Norm (restrict (I₀ ∪ shellBlock s u I₀ 0) u)) *
            ∑ m ∈ Finset.Ico 1 (shellCount s u I₀), l2Norm (restrict (shellBlock s u I₀ m) u) := by
            gcongr; exact Finset.sum_nonneg fun _ _ => l2Norm_nonneg _
      _ = (Real.sqrt 2 * ε * ∑ m ∈ Finset.Ico 1 (shellCount s u I₀),
              l2Norm (restrict (shellBlock s u I₀ m) u)) *
            l2Norm (restrict (I₀ ∪ shellBlock s u I₀ 0) u) := by ring
  by_cases htop : l2Norm (restrict (I₀ ∪ shellBlock s u I₀ 0) u) = 0
  · rw [htop, mul_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hε0)
      (Finset.sum_nonneg fun _ _ => l2Norm_nonneg _)
  · have htop_pos : 0 < l2Norm (restrict (I₀ ∪ shellBlock s u I₀ 0) u) :=
      lt_of_le_of_ne (l2Norm_nonneg _) (Ne.symm htop)
    have hcomb := hrip_lo.trans hdot_le
    rw [← l2Norm_sq, sq] at hcomb
    exact (mul_le_mul_iff_left₀ htop_pos).mp (by linarith)

private theorem one_sub_rip_pos {ε : ℝ} (hε : ε < 1 / (1 + Real.sqrt 2)) :
    0 < 1 - (1 + Real.sqrt 2) * ε := by
  have hpos1 : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  have := (lt_div_iff₀ hpos1).mp hε
  linarith

private theorem rip_cone_top_le {ε A Bsum T : ℝ} (hε0 : 0 ≤ ε)
    (hA : (1 - ε) * A ≤ Real.sqrt 2 * ε * Bsum) (hB : Bsum ≤ A + 2 * T) :
    (1 - (1 + Real.sqrt 2) * ε) * A ≤ 2 * Real.sqrt 2 * ε * T := by
  have hstep1 : (1 - ε) * A ≤ Real.sqrt 2 * ε * (A + 2 * T) :=
    hA.trans (mul_le_mul_of_nonneg_left hB (mul_nonneg (Real.sqrt_nonneg 2) hε0))
  linarith

private theorem rip_cone_l2 {ε A Bsum T : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 1 / (1 + Real.sqrt 2))
    (hA : (1 - ε) * A ≤ Real.sqrt 2 * ε * Bsum) (hB : Bsum ≤ A + 2 * T) :
    A + Bsum ≤ (2 * (1 + (Real.sqrt 2 - 1) * ε) / (1 - (1 + Real.sqrt 2) * ε)) * T := by
  have hden_pos : 0 < 1 - (1 + Real.sqrt 2) * ε := one_sub_rip_pos hε
  have hA_bound := rip_cone_top_le hε0 hA hB
  have htotal : (1 - (1 + Real.sqrt 2) * ε) * (A + Bsum) ≤
      2 * (1 + (Real.sqrt 2 - 1) * ε) * T := by
    have hAB : (1 - (1 + Real.sqrt 2) * ε) * (A + Bsum) ≤
        (1 - (1 + Real.sqrt 2) * ε) * (2 * A + 2 * T) :=
      mul_le_mul_of_nonneg_left (by linarith) hden_pos.le
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

private theorem rip_cone_l1 {ε A T L s_sqrt : ℝ} (hε : ε < 1 / (1 + Real.sqrt 2))
    (hs_sqrt : 0 ≤ s_sqrt)
    (hA_bound : (1 - (1 + Real.sqrt 2) * ε) * A ≤ 2 * Real.sqrt 2 * ε * T)
    (hL : L ≤ 2 * s_sqrt * (A + T)) :
    L ≤ (2 * (1 + (Real.sqrt 2 - 1) * ε) / (1 - (1 + Real.sqrt 2) * ε)) * (s_sqrt * T) := by
  have hden_pos : 0 < 1 - (1 + Real.sqrt 2) * ε := one_sub_rip_pos hε
  have hmul : (1 - (1 + Real.sqrt 2) * ε) * L ≤
      2 * s_sqrt * ((1 - (1 + Real.sqrt 2) * ε) * A + (1 - (1 + Real.sqrt 2) * ε) * T) := by
    have h1 := mul_le_mul_of_nonneg_left hL hden_pos.le
    exact h1.trans_eq (by ring)
  have h2 : 2 * s_sqrt * ((1 - (1 + Real.sqrt 2) * ε) * A + (1 - (1 + Real.sqrt 2) * ε) * T) ≤
      2 * (1 + (Real.sqrt 2 - 1) * ε) * (s_sqrt * T) := by
    have hsum : (1 - (1 + Real.sqrt 2) * ε) * A + (1 - (1 + Real.sqrt 2) * ε) * T ≤
        2 * Real.sqrt 2 * ε * T + (1 - (1 + Real.sqrt 2) * ε) * T := by
      gcongr
    calc 2 * s_sqrt * ((1 - (1 + Real.sqrt 2) * ε) * A + (1 - (1 + Real.sqrt 2) * ε) * T)
        ≤ 2 * s_sqrt * (2 * Real.sqrt 2 * ε * T + (1 - (1 + Real.sqrt 2) * ε) * T) :=
            mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = 2 * (1 + (Real.sqrt 2 - 1) * ε) * (s_sqrt * T) := by ring
  have htotal := hmul.trans h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

private theorem l1Norm_split_compl {κ : Type*} [Fintype κ] [DecidableEq κ]
    (I₀ : Finset κ) (u : κ → ℝ) :
    l1Norm u = l1Norm (restrict I₀ u) + l1Norm (restrict (Finset.univ \ I₀) u) := by
  simp only [l1Norm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ I₀ <;> simp [restrict, hj]

private theorem l2Norm_and_l1Norm_sub_le_of_isRIP_l1_restrict {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι κ ℝ} {ε : ℝ} {s : ℕ} (hs : 0 < s)
    (hrip : IsRIP W ε (2 * s)) (hε0 : 0 ≤ ε) (hε : ε < 1 / (1 + Real.sqrt 2))
    (I₀ : Finset κ) (hI₀ : I₀.card ≤ s) {x x' : κ → ℝ} (hW : W *ᵥ x' = W *ᵥ x)
    (hl1 : l1Norm x' ≤ l1Norm x) :
    l2Norm (x' - x) ≤
        (2 * (1 + (Real.sqrt 2 - 1) * ε) / (1 - (1 + Real.sqrt 2) * ε)) *
          (l1Norm (x - restrict I₀ x) / Real.sqrt s) ∧
      l1Norm (x' - x) ≤
        (2 * (1 + (Real.sqrt 2 - 1) * ε) / (1 - (1 + Real.sqrt 2) * ε)) *
          l1Norm (x - restrict I₀ x) := by
  have huW : W *ᵥ (x' - x) = 0 := by rw [Matrix.mulVec_sub, hW, sub_self]
  have hdisj₀ : Disjoint I₀ (shellBlock s (x' - x) I₀ 0) :=
    shellBlocks_disjoint_I₀ hs (x' - x) I₀ (Finset.mem_range.mpr (Nat.succ_pos _))
  have htop_le := l2Norm_top_le_of_mulVec_zero hs hrip hε0 I₀ hI₀ huW
  have htail_le := shellBlocks_tail_l2Norm_sum_le hs (x' - x) I₀
  have hcone := l1Norm_cone_of_l1Norm_le I₀ hl1
  have hI₀_l1 : l1Norm (restrict I₀ (x' - x)) ≤
      Real.sqrt s * l2Norm (restrict (I₀ ∪ shellBlock s (x' - x) I₀ 0) (x' - x)) := by
    have hcs := l1Norm_restrict_le_sqrt_card_mul_l2Norm I₀ (x' - x)
    have hsqrt_le : Real.sqrt I₀.card ≤ Real.sqrt s := Real.sqrt_le_sqrt (Nat.cast_le.mpr hI₀)
    have hnorm_le : l2Norm (restrict I₀ (x' - x)) ≤
        l2Norm (restrict (I₀ ∪ shellBlock s (x' - x) I₀ 0) (x' - x)) := by
      refine Real.sqrt_le_sqrt ?_
      rw [restrict_union hdisj₀ (x' - x), l2NormSq_add_eq_of_disjoint hdisj₀]
      exact le_add_of_nonneg_right (l2NormSq_nonneg _)
    calc l1Norm (restrict I₀ (x' - x))
        ≤ Real.sqrt I₀.card * l2Norm (restrict I₀ (x' - x)) := hcs
      _ ≤ Real.sqrt s * l2Norm (restrict (I₀ ∪ shellBlock s (x' - x) I₀ 0) (x' - x)) :=
          mul_le_mul hsqrt_le hnorm_le (l2Norm_nonneg _) (Real.sqrt_nonneg _)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)
  have hBsum_le :
      ∑ m ∈ Finset.Ico 1 (shellCount s (x' - x) I₀),
          l2Norm (restrict (shellBlock s (x' - x) I₀ m) (x' - x)) ≤
        l2Norm (restrict (I₀ ∪ shellBlock s (x' - x) I₀ 0) (x' - x)) +
          2 * (l1Norm (x - restrict I₀ x) / Real.sqrt s) := by
    have hdiv : l1Norm (restrict (Finset.univ \ I₀) (x' - x)) / Real.sqrt s ≤
        l1Norm (restrict I₀ (x' - x)) / Real.sqrt s +
          2 * (l1Norm (x - restrict I₀ x) / Real.sqrt s) := by
      calc l1Norm (restrict (Finset.univ \ I₀) (x' - x)) / Real.sqrt s
          ≤ (l1Norm (restrict I₀ (x' - x)) + 2 * l1Norm (x - restrict I₀ x)) / Real.sqrt s :=
              div_le_div_of_nonneg_right hcone hsqrt_pos.le
        _ = _ := by ring
    have hI₀_div : l1Norm (restrict I₀ (x' - x)) / Real.sqrt s ≤
        l2Norm (restrict (I₀ ∪ shellBlock s (x' - x) I₀ 0) (x' - x)) :=
      (div_le_iff₀ hsqrt_pos).mpr (by simpa only [mul_comm] using hI₀_l1)
    exact htail_le.trans (hdiv.trans (by linarith))
  have hsplit_u := shellBlocks_split_u hs (x' - x) I₀
  have hu_le : l2Norm (x' - x) ≤
      l2Norm (restrict (I₀ ∪ shellBlock s (x' - x) I₀ 0) (x' - x)) +
        ∑ m ∈ Finset.Ico 1 (shellCount s (x' - x) I₀),
          l2Norm (restrict (shellBlock s (x' - x) I₀ m) (x' - x)) := by
    calc l2Norm (x' - x)
        = l2Norm (restrict (I₀ ∪ shellBlock s (x' - x) I₀ 0) (x' - x) +
            ∑ m ∈ Finset.Ico 1 (shellCount s (x' - x) I₀),
              restrict (shellBlock s (x' - x) I₀ m) (x' - x)) := by
            nth_rw 1 [hsplit_u]
      _ ≤ l2Norm (restrict (I₀ ∪ shellBlock s (x' - x) I₀ 0) (x' - x)) +
            l2Norm (∑ m ∈ Finset.Ico 1 (shellCount s (x' - x) I₀),
              restrict (shellBlock s (x' - x) I₀ m) (x' - x)) := l2Norm_add_le _ _
      _ ≤ l2Norm (restrict (I₀ ∪ shellBlock s (x' - x) I₀ 0) (x' - x)) +
            ∑ m ∈ Finset.Ico 1 (shellCount s (x' - x) I₀),
              l2Norm (restrict (shellBlock s (x' - x) I₀ m) (x' - x)) := by
            gcongr
            exact l2Norm_sum_le (Finset.Ico 1 (shellCount s (x' - x) I₀))
              fun m => restrict (shellBlock s (x' - x) I₀ m) (x' - x)
  refine ⟨hu_le.trans (rip_cone_l2 hε0 hε htop_le hBsum_le), ?_⟩
  have hl1_u_le : l1Norm (x' - x) ≤
      2 * Real.sqrt s *
        (l2Norm (restrict (I₀ ∪ shellBlock s (x' - x) I₀ 0) (x' - x)) +
          l1Norm (x - restrict I₀ x) / Real.sqrt s) := by
    have hsplit_eq := l1Norm_split_compl I₀ (x' - x)
    have htail_id : Real.sqrt s * (l1Norm (x - restrict I₀ x) / Real.sqrt s) =
        l1Norm (x - restrict I₀ x) := mul_div_cancel₀ _ hsqrt_pos.ne'
    linarith
  have hA_bound := rip_cone_top_le hε0 htop_le hBsum_le
  have hl1_bound := rip_cone_l1 hε hsqrt_pos.le hA_bound hl1_u_le
  simpa only [mul_div_cancel₀ _ hsqrt_pos.ne'] using hl1_bound

private theorem rip_coeff_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / (1 + Real.sqrt 2)) :
    0 ≤ 2 * (1 + (Real.sqrt 2 - 1) * ε) / (1 - (1 + Real.sqrt 2) * ε) := by
  have hden_pos : 0 < 1 - (1 + Real.sqrt 2) * ε := one_sub_rip_pos hε
  have hnum_nn : 0 ≤ 2 * (1 + (Real.sqrt 2 - 1) * ε) := by
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have : 0 ≤ (Real.sqrt 2 - 1) * ε := mul_nonneg (by linarith) hε0
    linarith
  exact div_nonneg hnum_nn hden_pos.le

private theorem l1Norm_sub_restrict_filter_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x z : κ → ℝ) :
    l1Norm (x - restrict (Finset.univ.filter fun j => z j ≠ 0) x) ≤ l1Norm (x - z) := by
  simp only [l1Norm, Pi.sub_apply, restrict]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ Finset.univ.filter fun j => z j ≠ 0
  · simp [hj, abs_nonneg]
  · have hzj : z j = 0 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      exact hj
    simp [hj, hzj]

/-- **Stable `ℓ₁` recovery in `ℓ₂`** ([ShalevShwartzBenDavid2014, Theorem 23.8, §23.3, p. 332]):
if `W` is `(ε, 2 * s)`-RIP with `0 < s`, `0 ≤ ε`, and `ε < 1 / (1 + Real.sqrt 2)`, then any vector
`x'` matching `W *ᵥ x' = W *ᵥ x` with `l1Norm x' ≤ l1Norm x` satisfies
`l2Norm (x' - x) ≤ C(ε) * (l1Norm (x - z) / Real.sqrt s)` with
`C(ε) = 2 * (1 + (Real.sqrt 2 - 1) * ε) / (1 - (1 + Real.sqrt 2) * ε)`
for every `s`-sparse approximation `z` (`supportCard z ≤ s`). Quantifying over all `s`-sparse `z`
strictly generalizes the best `s`-sparse approximation in the source. -/
theorem l2Norm_sub_le_of_isRIP_l1 {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {ε : ℝ} {s : ℕ} (hs : 0 < s) (hrip : IsRIP W ε (2 * s)) (hε0 : 0 ≤ ε)
    (hε : ε < 1 / (1 + Real.sqrt 2)) {x x' : κ → ℝ}
    (hW : W *ᵥ x' = W *ᵥ x) (hl1 : l1Norm x' ≤ l1Norm x)
    {z : κ → ℝ} (hz : supportCard z ≤ s) :
    l2Norm (x' - x) ≤
      (2 * (1 + (Real.sqrt 2 - 1) * ε) / (1 - (1 + Real.sqrt 2) * ε)) *
        (l1Norm (x - z) / Real.sqrt s) := by
  classical
  let I₀ : Finset κ := Finset.univ.filter fun j => z j ≠ 0
  have htail := l1Norm_sub_restrict_filter_le x z
  have hcoeff_nn := rip_coeff_nonneg hε0 hε
  refine ((l2Norm_and_l1Norm_sub_le_of_isRIP_l1_restrict hs hrip hε0 hε I₀ hz hW hl1).1).trans ?_
  gcongr

/-- **Stable `ℓ₁` recovery in `ℓ₁`** ([ShalevShwartzBenDavid2014, Theorem 23.8, §23.3, p. 332]):
if `W` is `(ε, 2 * s)`-RIP with `0 ≤ ε` and `ε < 1 / (1 + Real.sqrt 2)`, then any vector `x'`
matching `W *ᵥ x' = W *ᵥ x` with `l1Norm x' ≤ l1Norm x` satisfies
`l1Norm (x' - x) ≤ (2 * (1 + (Real.sqrt 2 - 1) * ε) / (1 - (1 + Real.sqrt 2) * ε)) * l1Norm (x - z)`
for every `s`-sparse approximation `z` (`supportCard z ≤ s`). Quantifying over all `s`-sparse `z`
strictly generalizes the best `s`-sparse approximation in the source. -/
theorem l1Norm_sub_le_of_isRIP_l1 {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {ε : ℝ} {s : ℕ} (hrip : IsRIP W ε (2 * s)) (hε0 : 0 ≤ ε)
    (hε : ε < 1 / (1 + Real.sqrt 2)) {x x' : κ → ℝ}
    (hW : W *ᵥ x' = W *ᵥ x) (hl1 : l1Norm x' ≤ l1Norm x)
    {z : κ → ℝ} (hz : supportCard z ≤ s) :
    l1Norm (x' - x) ≤
      (2 * (1 + (Real.sqrt 2 - 1) * ε) / (1 - (1 + Real.sqrt 2) * ε)) * l1Norm (x - z) := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hz0 : z = 0 := by
      ext j
      by_contra hj
      have : 1 ≤ supportCard z :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      omega
    have hl1_sub : l1Norm (x' - x) ≤ 2 * l1Norm x := by
      have htri : l1Norm (x' - x) ≤ l1Norm x' + l1Norm x := by
        simp only [l1Norm, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => abs_sub (x' j) (x j)
      linarith
    have hden_pos : 0 < 1 - (1 + Real.sqrt 2) * ε := one_sub_rip_pos hε
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have htwo_le : (2 : ℝ) ≤
        2 * (1 + (Real.sqrt 2 - 1) * ε) / (1 - (1 + Real.sqrt 2) * ε) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith
    rw [hz0, sub_zero]
    calc l1Norm (x' - x) ≤ 2 * l1Norm x := hl1_sub
      _ ≤ (2 * (1 + (Real.sqrt 2 - 1) * ε) / (1 - (1 + Real.sqrt 2) * ε)) * l1Norm x :=
          mul_le_mul_of_nonneg_right htwo_le (l1Norm_nonneg x)
  · let I₀ : Finset κ := Finset.univ.filter fun j => z j ≠ 0
    have htail := l1Norm_sub_restrict_filter_le x z
    have hcoeff_nn := rip_coeff_nonneg hε0 hε
    refine ((l2Norm_and_l1Norm_sub_le_of_isRIP_l1_restrict hs hrip hε0 hε I₀ hz hW hl1).2).trans ?_
    exact mul_le_mul_of_nonneg_left htail hcoeff_nn

/-- **Exact `ℓ₁` recovery (basis pursuit)** ([ShalevShwartzBenDavid2014, Theorem 23.7, p. 332]):
if `W` is `(ε, 2 * s)`-RIP with `ε < 1 / (1 + Real.sqrt 2)`, then any vector `x'` matching
`W *ᵥ x' = W *ᵥ x` with `l1Norm x' ≤ l1Norm x` recovers every `s`-sparse vector `x` exactly
(`x' = x`). -/
theorem eq_of_isRIP_l1 {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {ε : ℝ} {s : ℕ} (hrip : IsRIP W ε (2 * s))
    (hε : ε < 1 / (1 + Real.sqrt 2)) {x x' : κ → ℝ} (hx : supportCard x ≤ s)
    (hW : W *ᵥ x' = W *ᵥ x) (hl1 : l1Norm x' ≤ l1Norm x) :
    x' = x := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hx0 : x = 0 := by
      ext j
      by_contra hj
      have : 1 ≤ supportCard x :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      omega
    rw [hx0, show l1Norm (0 : κ → ℝ) = 0 by simp [l1Norm]] at hl1
    exact (l1Norm_eq_zero.mp (le_antisymm hl1 (l1Norm_nonneg x'))).trans hx0.symm
  · have hrip0 : IsRIP W (max ε 0) (2 * s) := hrip.mono_eps (le_max_left ε 0)
    have hε0' : max ε 0 < 1 / (1 + Real.sqrt 2) :=
      max_lt hε (div_pos one_pos (by positivity))
    have hbound := l2Norm_sub_le_of_isRIP_l1 hs hrip0 (le_max_right ε 0) hε0' hW hl1 hx
    rw [sub_self, show l1Norm (0 : κ → ℝ) = 0 by simp [l1Norm], zero_div, mul_zero] at hbound
    exact sub_eq_zero.mp (l2Norm_eq_zero.mp (le_antisymm hbound (l2Norm_nonneg _)))

end L1Recovery

end Cslib.MachineLearning.CompressedSensing
