/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, matrix scaling for nonnegative matrices)

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Matrix scaling for nonnegative real matrices

Self-contained formalization of row/column diagonal scaling, combinatorial **Property-S**, the
matrix scaling theorem of Rothblum and Schneider [RothblumSchneider1989, Theorem 3]
([DvirSarafWigderson2014, Theorem 2.3]), and the `ℓ₂`-norm scaling corollary
[BarakDvirWigdersonYehudayoff2011] ([DvirSarafWigderson2014, Corollary 2.4]).

## Main definitions

* `Cslib.LinearAlgebra.MatrixScaling.scaleMatrix`: entrywise scaling `(i, j) ↦ ρ i * A i j * γ j`.
* `Cslib.LinearAlgebra.MatrixScaling.IsRowColScaling`: positive real row/column scaling relation.
* `Cslib.LinearAlgebra.MatrixScaling.HasPropertyS`: Property-S zero-submatrix condition.

## Main results

* `Cslib.LinearAlgebra.MatrixScaling.rank_scaleMatrix`,
  `Cslib.LinearAlgebra.MatrixScaling.IsRowColScaling.rank_eq`: scaling preserves `Matrix.rank`.
* `Cslib.LinearAlgebra.MatrixScaling.mul_sum_le_mul_sum_of_threshold`,
  `Cslib.LinearAlgebra.MatrixScaling.hasPropertyS_dual_nonneg`: finite layer-cake summation
  comparison and dual nonnegativity inequality for Property-S.
* `Cslib.LinearAlgebra.MatrixScaling.hasPropertyS_iff_exists_balanced_support`: Farkas/layer-cake
  characterization of Property-S via nonnegative balanced support matrices.
* `Cslib.LinearAlgebra.MatrixScaling.exists_scaling_of_propertyS`: [RothblumSchneider1989,
  Theorem 3] / [DvirSarafWigderson2014, Theorem 2.3].
* `Cslib.LinearAlgebra.MatrixScaling.exists_l2_scaling_of_propertyS`:
  [BarakDvirWigdersonYehudayoff2011] / [DvirSarafWigderson2014, Corollary 2.4].

## References

* [U. Rothblum and H. Schneider, *Scaling of matrices which have prespecified row sums and column
  sums via optimization*][RothblumSchneider1989], Theorem 3
* [B. Barak, Z. Dvir, A. Wigderson, and A. Yehudayoff, *Rank bounds for design matrices with
  applications to combinatorial geometry and locally correctable
  codes*][BarakDvirWigdersonYehudayoff2011]
* [Z. Dvir, S. Saraf, and A. Wigderson, *Improved rank bounds for design matrices and a new proof
  of Kelly's theorem*][DvirSarafWigderson2014], Section 2 (Definitions 2.1–2.2, Theorem 2.3,
  Corollary 2.4)
-/

public section

namespace Cslib.LinearAlgebra.MatrixScaling

open Finset Matrix
open scoped BigOperators

/-! ### Row/column diagonal scaling -/

/-- Entrywise row/column scaling `SC(A, ρ, γ)` multiplying entry `(i, j)` by `ρ i * γ j`
([DvirSarafWigderson2014, Definition 2.1]). -/
@[expose] def scaleMatrix {m n K : Type*} [Mul K] (A : Matrix m n K) (ρ : m → K) (γ : n → K) :
    Matrix m n K :=
  Matrix.of fun i j => ρ i * A i j * γ j

/-- Entrywise evaluation of `scaleMatrix`. -/
@[simp, scoped grind =]
theorem scaleMatrix_apply {m n K : Type*} [Mul K] (A : Matrix m n K) (ρ : m → K) (γ : n → K)
    (i : m) (j : n) : scaleMatrix A ρ γ i j = ρ i * A i j * γ j := rfl

/-- `scaleMatrix A ρ γ` equals `diagonal ρ * A * diagonal γ`. -/
theorem scaleMatrix_eq_diagonal_mul_mul_diagonal {m n K : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommSemiring K]
    (A : Matrix m n K) (ρ : m → K) (γ : n → K) :
    scaleMatrix A ρ γ = Matrix.diagonal ρ * A * Matrix.diagonal γ := by
  ext i j
  simp only [scaleMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Scaling by nonzero row and column coefficients preserves the zero/nonzero support pattern. -/
@[scoped grind =]
theorem scaleMatrix_ne_zero_iff {m n K : Type*} [MulZeroClass K] [NoZeroDivisors K]
    (A : Matrix m n K) {ρ : m → K} {γ : n → K} (hρ : ∀ i, ρ i ≠ 0) (hγ : ∀ j, γ j ≠ 0)
    (i : m) (j : n) : scaleMatrix A ρ γ i j ≠ 0 ↔ A i j ≠ 0 :=
  ⟨fun h => (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2,
   fun h => mul_ne_zero (mul_ne_zero (hρ i) h) (hγ j)⟩

/-- Scaling by nonzero row and column coefficients over a field preserves `Matrix.rank`
([DvirSarafWigderson2014, Definition 2.1]). -/
theorem rank_scaleMatrix {m n K : Type*} [Finite m] [Finite n] [Field K]
    (A : Matrix m n K) {ρ : m → K} {γ : n → K} (hρ : ∀ i, ρ i ≠ 0) (hγ : ∀ j, γ j ≠ 0) :
    (scaleMatrix A ρ γ).rank = A.rank := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have h2 : A = Matrix.diagonal (fun i => (ρ i)⁻¹) * scaleMatrix A ρ γ *
      Matrix.diagonal (fun j => (γ j)⁻¹) := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, scaleMatrix_apply]
    field_simp [hρ i, hγ j]
  refine le_antisymm ?_ ?_
  · rw [scaleMatrix_eq_diagonal_mul_mul_diagonal]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [h2]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Positive real row/column scaling relation between two real matrices of the same shape
([DvirSarafWigderson2014, Definition 2.1 & Theorem 2.3]). -/
@[expose] def IsRowColScaling {m n : Type*} (A A' : Matrix m n ℝ) : Prop :=
  ∃ (r : m → ℝ) (c : n → ℝ),
    (∀ i, 0 < r i) ∧ (∀ j, 0 < c j) ∧ ∀ i j, A' i j = r i * A i j * c j

/-- `IsRowColScaling` is reflexive. -/
theorem IsRowColScaling.refl {m n : Type*} (A : Matrix m n ℝ) : IsRowColScaling A A :=
  ⟨fun _ => 1, fun _ => 1, fun _ => zero_lt_one, fun _ => zero_lt_one,
    fun _ _ => by simp only [one_mul, mul_one]⟩

/-- `IsRowColScaling` is symmetric. -/
theorem IsRowColScaling.symm {m n : Type*} {A A' : Matrix m n ℝ} (h : IsRowColScaling A A') :
    IsRowColScaling A' A := by
  rcases h with ⟨r, c, hr, hc, hEq⟩
  refine ⟨fun i => (r i)⁻¹, fun j => (c j)⁻¹, fun i => inv_pos.mpr (hr i),
    fun j => inv_pos.mpr (hc j), fun i j => ?_⟩
  rw [hEq i j]
  field_simp [(hr i).ne', (hc j).ne']

/-- `IsRowColScaling` is transitive. -/
theorem IsRowColScaling.trans {m n : Type*} {A B C : Matrix m n ℝ}
    (hAB : IsRowColScaling A B) (hBC : IsRowColScaling B C) : IsRowColScaling A C := by
  rcases hAB with ⟨r₁, c₁, hr₁, hc₁, h₁⟩
  rcases hBC with ⟨r₂, c₂, hr₂, hc₂, h₂⟩
  refine ⟨fun i => r₂ i * r₁ i, fun j => c₁ j * c₂ j, fun i => mul_pos (hr₂ i) (hr₁ i),
    fun j => mul_pos (hc₁ j) (hc₂ j), fun i j => ?_⟩
  rw [h₂ i j, h₁ i j]
  ring

/-- Positive row/column scaling preserves matrix rank over `ℝ`. -/
theorem IsRowColScaling.rank_eq {m n : Type*} [Finite m] [Finite n] {A A' : Matrix m n ℝ}
    (h : IsRowColScaling A A') : A'.rank = A.rank := by
  rcases h with ⟨r, c, hr, hc, hEq⟩
  rw [Matrix.ext hEq]
  exact rank_scaleMatrix A (fun i => (hr i).ne') (fun j => (hc j).ne')

/-- Positive row/column scaling preserves the zero/nonzero support pattern. -/
theorem IsRowColScaling.ne_zero_iff {m n : Type*} {A A' : Matrix m n ℝ}
    (h : IsRowColScaling A A') (i : m) (j : n) : A' i j ≠ 0 ↔ A i j ≠ 0 := by
  rcases h with ⟨r, c, hr, hc, hEq⟩
  have hmat : A' = scaleMatrix A r c := Matrix.ext hEq
  have hρ : ∀ i, r i ≠ 0 := fun i => (hr i).ne'
  have hγ : ∀ j, c j ≠ 0 := fun j => (hc j).ne'
  rw [hmat]
  grind

/-! ### Property-S and balanced support equivalence -/

/-- **Property-S** ([DvirSarafWigderson2014, Definition 2.2]): every zero submatrix `I × J` of an
`m × n` matrix `A` satisfies `|I| * |n| + |J| * |m| ≤ |m| * |n|`. -/
@[expose] def HasPropertyS {m n α : Type*} [Fintype m] [Fintype n] [Zero α] (A : Matrix m n α) :
    Prop :=
  ∀ (I : Finset m) (J : Finset n),
    (∀ i ∈ I, ∀ j ∈ J, A i j = 0) →
    I.card * Fintype.card n + J.card * Fintype.card m ≤ Fintype.card m * Fintype.card n

/-- Division form of `HasPropertyS` for nonempty dimensions. -/
theorem hasPropertyS_iff_div {m n α : Type*} [Fintype m] [Fintype n] [Zero α]
    (hm : 0 < Fintype.card m) (hn : 0 < Fintype.card n) (A : Matrix m n α) :
    HasPropertyS A ↔
      ∀ (I : Finset m) (J : Finset n), (∀ i ∈ I, ∀ j ∈ J, A i j = 0) →
        (I.card : ℝ) / Fintype.card m + (J.card : ℝ) / Fintype.card n ≤ 1 := by
  have hmR : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hn
  refine ⟨fun hA I J hz => ?_, fun hA I J hz => ?_⟩
  · have hnat := hA I J hz
    rw [div_add_div _ _ hmR.ne' hnR.ne', div_le_one (mul_pos hmR hnR)]
    cast_linarith
  · have hdiv := hA I J hz
    rw [div_add_div _ _ hmR.ne' hnR.ne', div_le_one (mul_pos hmR hnR)] at hdiv
    exact_mod_cast (show (I.card : ℝ) * Fintype.card n + (J.card : ℝ) * Fintype.card m ≤
      (Fintype.card m : ℝ) * Fintype.card n by linarith)

/-- `HasPropertyS` depends only on the zero/nonzero support pattern of a matrix. -/
theorem hasPropertyS_congr_support {m n α β : Type*} [Fintype m] [Fintype n] [Zero α] [Zero β]
    {A : Matrix m n α} {B : Matrix m n β} (h : ∀ i j, A i j = 0 ↔ B i j = 0) :
    HasPropertyS A ↔ HasPropertyS B :=
  ⟨fun hS I J hz => hS I J fun i hi j hj => (h i j).mpr (hz i hi j hj),
   fun hS I J hz => hS I J fun i hi j hj => (h i j).mp (hz i hi j hj)⟩

private lemma sum_step_ite_le_eq {r : ℕ} (a : Fin (r + 1) → ℝ) (h0 : a 0 = 0)
    (hmono : Monotone a) {p : Fin (r + 1)} :
    ∑ k : Fin r, (if a k.succ ≤ a p then a k.succ - a k.castSucc else 0) = a p := by
  have hterm : ∀ k : Fin r,
      (if a k.succ ≤ a p then a k.succ - a k.castSucc else 0) =
      (if k.val < p.val then a k.succ - a k.castSucc else 0) := fun k => by
    by_cases hlt : k.val < p.val
    · rw [ite_eq_left (hmono (show k.succ ≤ p from hlt)), ite_eq_left hlt]
    · rw [ite_eq_right hlt]
      split_ifs with hle
      · linarith [hmono (Nat.le_of_not_lt hlt : p ≤ k.castSucc), hmono (Fin.castSucc_le_succ k)]
      · rfl
  simp_rw [hterm, ← Finset.sum_filter]
  clear hterm
  induction p using Fin.induction with
  | zero =>
    rw [Finset.filter_eq_empty_iff.mpr fun k _ => Nat.not_lt_zero k.val, Finset.sum_empty, h0]
  | succ j ih =>
    have hfilt : (Finset.univ.filter fun k : Fin r => k.val < j.succ.val) =
        insert j (Finset.univ.filter fun k : Fin r => k.val < j.castSucc.val) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, true_and,
        Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      omega
    rw [hfilt, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_univ,
      Fin.val_castSucc, lt_self_iff_false, and_false, not_false_eq_true]), ih]
    ring

private lemma sum_eq_sum_step_card {ι : Type*} [Fintype ι] {r : ℕ} (a : Fin (r + 1) → ℝ)
    (h0 : a 0 = 0) (hmono : Monotone a) {f : ι → ℝ} (hf : ∀ x, ∃ p, a p = f x) :
    ∑ x : ι, f x = ∑ k : Fin r, (a k.succ - a k.castSucc) *
      ((Finset.univ.filter fun x : ι => a k.succ ≤ f x).card : ℝ) := by
  classical
  have h1 : ∀ x : ι, f x = ∑ k : Fin r, (if a k.succ ≤ f x then a k.succ - a k.castSucc else 0) :=
    fun x => by
      obtain ⟨p, hp⟩ := hf x
      exact hp ▸ (sum_step_ite_le_eq a h0 hmono).symm
  calc ∑ x : ι, f x
      = ∑ x : ι, ∑ k : Fin r, (if a k.succ ≤ f x then a k.succ - a k.castSucc else 0) :=
          Finset.sum_congr rfl fun x _ => h1 x
    _ = ∑ k : Fin r, ∑ x : ι, (if a k.succ ≤ f x then a k.succ - a k.castSucc else 0) :=
          Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, mul_comm]

/-- **Finite layer-cake comparison**: if `u : m → ℝ` and `w : n → ℝ` are nonnegative and every
superlevel-set count satisfies `|m| * |{j | t ≤ w j}| ≤ |n| * |{i | t ≤ u i}|`, then
`|m| * ∑ j, w j ≤ |n| * ∑ i, u i`. -/
theorem mul_sum_le_mul_sum_of_threshold {m n : Type*} [Fintype m] [Fintype n]
    {u : m → ℝ} {w : n → ℝ} (hu : ∀ i, 0 ≤ u i) (hw : ∀ j, 0 ≤ w j)
    (hthresh : ∀ t : ℝ,
      letI := Classical.decPred fun j : n => t ≤ w j
      letI := Classical.decPred fun i : m => t ≤ u i
      (Fintype.card m : ℝ) * ((Finset.univ.filter fun j => t ≤ w j).card : ℝ) ≤
      (Fintype.card n : ℝ) * ((Finset.univ.filter fun i => t ≤ u i).card : ℝ)) :
    (Fintype.card m : ℝ) * ∑ j, w j ≤ (Fintype.card n : ℝ) * ∑ i, u i := by
  classical
  let S : Finset ℝ := insert (0 : ℝ) ((Finset.univ.image u) ∪ (Finset.univ.image w))
  let L : List ℝ := S.sort (· ≤ ·)
  have hlen : 0 < L.length := by
    rw [Finset.length_sort]
    exact Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 _⟩
  set r := L.length - 1
  have hr : r + 1 = L.length := Nat.sub_add_cancel hlen
  let a : Fin (r + 1) → ℝ := fun k => L.get (k.cast hr)
  have hmono : Monotone a := fun _ _ hle =>
    (eq_or_lt_of_le hle).elim (fun h => h ▸ le_rfl) fun hlt =>
      List.pairwise_iff_get.mp (Finset.pairwise_sort S (· ≤ ·)) _ _ hlt
  have hmem_a : ∀ x ∈ S, ∃ p : Fin (r + 1), a p = x := fun x hx =>
    let ⟨k, hk⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hx)
    ⟨k.cast hr.symm, (congrArg L.get (Fin.ext rfl)).trans hk⟩
  have ha0 : a 0 = 0 := by
    obtain ⟨p0, hp0⟩ := hmem_a 0 (Finset.mem_insert_self 0 _)
    refine le_antisymm (hp0 ▸ hmono (Fin.zero_le p0)) ?_
    have h0S : a 0 ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem L _)
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at h0S
    rcases h0S with h | ⟨i, h⟩ | ⟨j, h⟩
    · exact h.symm.le
    · exact h ▸ hu i
    · exact h ▸ hw j
  rw [sum_eq_sum_step_card a ha0 hmono fun j => hmem_a (w j) (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem w (Finset.mem_univ j)))),
      sum_eq_sum_step_card a ha0 hmono fun i => hmem_a (u i) (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ i)))),
      Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    have ht := hthresh (a k.succ)
    convert mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr (hmono (Fin.castSucc_le_succ k))) using 1
    · ring
    · ring

private lemma sum_support_subtype {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (x : {p : m × n // A p.1 p.2 ≠ 0} → ℝ)
    (P : m × n → Prop) [DecidablePred P] :
    (∑ e : {p : m × n // A p.1 p.2 ≠ 0}, if P e.val then x e else 0) =
      ∑ p : m × n, if P p then (if h : A p.1 p.2 ≠ 0 then x ⟨p, h⟩ else 0) else 0 := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun p : m × n => A p.1 p.2 ≠ 0) fun p _ hne hA0 => by
    apply hne
    simp only [dite_eq_right (not_not.mpr hA0), ite_self]]
  exact Finset.sum_bij (fun e _ => e.val)
    (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
    (fun e _ => by simp only [dite_eq_left e.property])

/-- **Dual nonnegativity for Property-S**: if `A : Matrix m n ℝ` (`0 < |m|`) satisfies Property-S
and `0 ≤ u i + v j` whenever `A i j ≠ 0`, then `0 ≤ |n| * ∑ i, u i + |m| * ∑ j, v j`. -/
theorem hasPropertyS_dual_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (hm : 0 < Fintype.card m) {A : Matrix m n ℝ} (hS : HasPropertyS A)
    {u : m → ℝ} {v : n → ℝ} (huv : ∀ i j, A i j ≠ 0 → 0 ≤ u i + v j) :
    0 ≤ (Fintype.card n : ℝ) * ∑ i : m, u i + (Fintype.card m : ℝ) * ∑ j : n, v j := by
  classical
  let c : ℝ := (Finset.univ.image u).min' ((Finset.card_pos.mp hm).image u)
  let u' : m → ℝ := fun i => u i - c
  let w : n → ℝ := fun j => max (-(v j + c)) 0
  have hu0 : ∀ i, 0 ≤ u' i := fun i =>
    sub_nonneg.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem u (Finset.mem_univ i)))
  have hlayer := mul_sum_le_mul_sum_of_threshold hu0 (fun j => le_max_right _ 0) fun t => by
    let I := Finset.univ.filter fun i : m => u' i < t
    let J := Finset.univ.filter fun j : n => t ≤ w j
    have hzero : ∀ i ∈ I, ∀ j ∈ J, A i j = 0 := fun i hi j hj => by
      by_contra hne
      have h1 : w j ≤ u' i := max_le (by linarith [huv i j hne]) (hu0 i)
      linarith [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
    have hIcard : I.card + (Finset.univ.filter fun i : m => t ≤ u' i).card = Fintype.card m := by
      rw [Finset.filter_congr (q := fun i : m => ¬ u' i < t) fun _ _ => not_lt.symm]
      exact (Finset.card_filter_add_card_filter_not (s := Finset.univ) _).trans Finset.card_univ
    have hnat : J.card * Fintype.card m ≤
        (Finset.univ.filter fun i : m => t ≤ u' i).card * Fintype.card n := by
      have := hS I J hzero
      nlinarith
    cast_linarith [hnat]
  have hsum_v : -(∑ j : n, w j) ≤ ∑ j : n, (v j + c) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => by linarith [le_max_left (-(v j + c)) (0 : ℝ)]
  have hshift : (Fintype.card n : ℝ) * ∑ i : m, u' i + (Fintype.card m : ℝ) * ∑ j : n, (v j + c) =
      (Fintype.card n : ℝ) * ∑ i : m, u i + (Fintype.card m : ℝ) * ∑ j : n, v j := by
    simp only [u', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have hmR : (0 : ℝ) ≤ Fintype.card m := Nat.cast_nonneg _
  nlinarith

/-- **Balanced support characterization of Property-S**: for nonempty finite dimensions `m, n` and
a real matrix `A : Matrix m n ℝ`, `HasPropertyS A` holds if and only if there exists a nonnegative
matrix `W` supported on `supp(A)` with all row sums `1` and all column sums `|m| / |n|`. -/
theorem hasPropertyS_iff_exists_balanced_support {m n : Type*} [Fintype m] [Fintype n]
    (hm : 0 < Fintype.card m) (hn : 0 < Fintype.card n) (A : Matrix m n ℝ) :
    HasPropertyS A ↔
      ∃ W : Matrix m n ℝ,
        (∀ i j, 0 ≤ W i j) ∧ (∀ i j, A i j = 0 → W i j = 0) ∧
        (∀ i, ∑ j, W i j = 1) ∧ (∀ j, ∑ i, W i j = (Fintype.card m : ℝ) / Fintype.card n) := by
  classical
  have hmR : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hn
  constructor
  · intro hS
    let E := {p : m × n // A p.1 p.2 ≠ 0}
    let T : Matrix (m ⊕ n) E ℝ := Matrix.of fun s e =>
      match s with
      | Sum.inl i => if e.val.1 = i then 1 else 0
      | Sum.inr j => if e.val.2 = j then 1 else 0
    let b : m ⊕ n → ℝ := Sum.elim (fun _ => 1) (fun _ => (Fintype.card m : ℝ) / Fintype.card n)
    have hFarkas : ∃ x : E → ℝ, 0 ≤ x ∧ T *ᵥ x = b := by
      rw [Cslib.ForMathlib.Matrix.exists_nonneg_mulVec_eq_iff]
      intro y hy
      have hnonneg := hasPropertyS_dual_nonneg hm hS (u := fun i => y (Sum.inl i))
        (v := fun j => y (Sum.inr j)) fun i j hne => by
          simpa only [Pi.zero_apply, vecMul, dotProduct, Fintype.sum_sum_type, T, Matrix.of_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using
            hy ⟨(i, j), hne⟩
      have hdot : y ⬝ᵥ b = ((Fintype.card n : ℝ) * ∑ i : m, y (Sum.inl i) +
          (Fintype.card m : ℝ) * ∑ j : n, y (Sum.inr j)) / Fintype.card n := by
        simp only [dotProduct, Fintype.sum_sum_type, b, Sum.elim_inl, Sum.elim_inr, mul_one,
          ← Finset.sum_mul]
        field_simp [hnR.ne']
      rw [hdot]
      exact div_nonneg hnonneg hnR.le
    rcases hFarkas with ⟨x, hx0, hTx⟩
    let W : Matrix m n ℝ := Matrix.of fun i j => if h : A i j ≠ 0 then x ⟨(i, j), h⟩ else 0
    refine ⟨W, fun i j => by
        simp only [W, Matrix.of_apply]
        split_ifs with h
        exacts [hx0 _, le_rfl],
      fun i j h0 => by simp only [W, Matrix.of_apply, dite_eq_right (not_not.mpr h0)],
      fun i => ?_, fun j => ?_⟩
    · have hi := congrFun hTx (Sum.inl i)
      simp only [mulVec, dotProduct, T, Matrix.of_apply, b, Sum.elim_inl, ite_mul, one_mul,
        zero_mul] at hi
      rw [← hi, sum_support_subtype x (fun p => p.1 = i), Fintype.sum_prod_type, Finset.sum_comm]
      simp only [W, Matrix.of_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · have hj := congrFun hTx (Sum.inr j)
      simp only [mulVec, dotProduct, T, Matrix.of_apply, b, Sum.elim_inr, ite_mul, one_mul,
        zero_mul] at hj
      rw [← hj, sum_support_subtype x (fun p => p.2 = j), Fintype.sum_prod_type]
      simp only [W, Matrix.of_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rintro ⟨W, hW0, hWsupp, hWrow, hWcol⟩
    rw [hasPropertyS_iff_div hm hn]
    intro I J hzero
    have hsum2 : ∑ j ∈ Jᶜ, ∑ i ∈ I, W i j = (I.card : ℝ) := by
      rw [Finset.sum_comm]
      calc ∑ i ∈ I, ∑ j ∈ Jᶜ, W i j
          = ∑ i ∈ I, ∑ j : n, W i j := Finset.sum_congr rfl fun i hi => by
              rw [← Finset.sum_add_sum_compl J (fun j => W i j),
                Finset.sum_eq_zero fun j hj => hWsupp i j (hzero i hi j hj), zero_add]
        _ = (I.card : ℝ) := by simp only [hWrow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hle : (I.card : ℝ) ≤ ((Fintype.card n : ℝ) - J.card) *
        ((Fintype.card m : ℝ) / Fintype.card n) := by
      rw [← Nat.cast_sub (Finset.card_le_univ J)]
      exact hsum2 ▸ (Finset.sum_le_sum fun j _ =>
        Finset.sum_le_univ_sum_of_nonneg fun i => hW0 i j).trans_eq (by
          simp only [hWcol, Finset.sum_const, Finset.card_compl, nsmul_eq_mul])
    have hle' : (I.card : ℝ) / Fintype.card m ≤ 1 - (J.card : ℝ) / Fintype.card n := by
      rw [div_le_iff₀ hmR, show (1 - (J.card : ℝ) / Fintype.card n) * Fintype.card m =
        ((Fintype.card n : ℝ) - J.card) * ((Fintype.card m : ℝ) / Fintype.card n) by
          field_simp [hnR.ne']]
      exact hle
    linarith

/-! ### Convex potential minimization

Potential minimization proving [RothblumSchneider1989] Theorem 3 /
[DvirSarafWigderson2014] Theorem 2.3. -/

private noncomputable def scalingPot {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) : ℝ :=
  (∑ i : m, ∑ j : n, A i j * Real.exp (x i + y j)) -
    (∑ i : m, x i) - ((Fintype.card m : ℝ) / Fintype.card n) * ∑ j : n, y j

private noncomputable def expEnergy {m n : Type*} [Fintype m] [Fintype n]
    (x : m → ℝ) (y : n → ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, Real.exp (x i + y j)

private noncomputable def regPot {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (δ : ℝ) (x : m → ℝ) (y : n → ℝ) : ℝ :=
  scalingPot A x y + δ * expEnergy x y

private lemma regPot_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (δ : ℝ) (x : m → ℝ) (y : n → ℝ) :
    regPot A δ x y = (∑ i : m, ∑ j : n, (A i j + δ) * Real.exp (x i + y j)) -
        (∑ i : m, x i) - ((Fintype.card m : ℝ) / Fintype.card n) * ∑ j : n, y j := by
  simp only [regPot, scalingPot, expEnergy, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  ring

private lemma regPot_shift {m n : Type*} [Fintype m] [Fintype n]
    (hn : 0 < Fintype.card n) (A : Matrix m n ℝ) (δ : ℝ) (x : m → ℝ) (y : n → ℝ) (c : ℝ) :
    regPot A δ (fun i => x i + c) (fun j => y j - c) = regPot A δ x y := by
  have hnR : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [regPot_eq_sum, show ∀ i j, x i + c + (y j - c) = x i + y j from fun _ _ => by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hnR]
  ring

private lemma scalingPot_bddBelow {m n : Type*} [Fintype m] [Fintype n]
    {A W : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hW0 : ∀ i j, 0 ≤ W i j) (hWsupp : ∀ i j, A i j = 0 → W i j = 0)
    (hWrow : ∀ i, ∑ j, W i j = 1)
    (hWcol : ∀ j, ∑ i, W i j = (Fintype.card m : ℝ) / Fintype.card n) :
    ∃ B : ℝ, ∀ x y, B ≤ scalingPot A x y := by
  classical
  refine ⟨(Fintype.card m : ℝ) -
      ∑ i : m, ∑ j : n, (if W i j = 0 then 0 else W i j * Real.log (W i j / A i j)), fun x y => ?_⟩
  have hsum :
      ∑ i : m, ∑ j : n, (W i j + W i j * (x i + y j) -
        (if W i j = 0 then 0 else W i j * Real.log (W i j / A i j))) ≤
      ∑ i : m, ∑ j : n, A i j * Real.exp (x i + y j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      by_cases h0 : W i j = 0
      · rw [h0, ite_eq_left rfl]
        simp only [zero_add, zero_mul, sub_zero]
        exact mul_nonneg (hA i j) (Real.exp_pos _).le
      · rw [ite_eq_right h0]
        have hWp : 0 < W i j := lt_of_le_of_ne (hW0 i j) (Ne.symm h0)
        have hAp : 0 < A i j := lt_of_le_of_ne (hA i j) fun h => h0 (hWsupp i j h.symm)
        have hlog := Real.add_one_le_exp (x i + y j - Real.log (W i j / A i j))
        rw [Real.exp_sub, Real.exp_log (div_pos hWp hAp)] at hlog
        have hrhs : W i j * (Real.exp (x i + y j) / (W i j / A i j)) =
            A i j * Real.exp (x i + y j) := by field_simp [hWp.ne', hAp.ne']
        linarith [mul_le_mul_of_nonneg_left hlog hWp.le]
  have hWsum : ∑ i : m, ∑ j : n, W i j = (Fintype.card m : ℝ) := by
    simp only [hWrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hWlin : ∑ i : m, ∑ j : n, W i j * (x i + y j) =
      (∑ i : m, x i) + ((Fintype.card m : ℝ) / Fintype.card n) * ∑ j : n, y j := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hWrow i, one_mul]
    · rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hWcol j]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hWsum, hWlin] at hsum
  simp only [scalingPot]
  linarith

private lemma spread_and_avg_le {ι : Type*} [Fintype ι] (hι : 0 < Fintype.card ι)
    {f : ι → ℝ} {M : ℝ} (hM : ∀ i, f i ≤ M) :
    (∑ k : ι, f k) / (Fintype.card ι : ℝ) ≤ M ∧
    ∀ i : ι, M - f i ≤ (Fintype.card ι : ℝ) * (M - (∑ k : ι, f k) / (Fintype.card ι : ℝ)) := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  refine ⟨(div_le_iff₀ hpos).mpr <| by
      simpa only [Finset.card_univ, nsmul_eq_mul, mul_comm] using
        Finset.sum_le_card_nsmul Finset.univ f M fun k _ => hM k,
    fun i => ?_⟩
  have hsum := Finset.single_le_sum (f := fun k => M - f k)
    (fun k _ => sub_nonneg.mpr (hM k)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have heq : (Fintype.card ι : ℝ) * M - ∑ k : ι, f k =
      (Fintype.card ι : ℝ) * (M - (∑ k : ι, f k) / (Fintype.card ι : ℝ)) := by
    field_simp [hpos.ne']
  linarith

private lemma regPot_coercive_bound {m n : Type*} [Fintype m] [Fintype n]
    (hm : 0 < Fintype.card m) (hn : 0 < Fintype.card n)
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) {δ : ℝ} (hδ : 0 < δ)
    (j₀ : n) (x : m → ℝ) (y : n → ℝ) (hy0 : y j₀ = 0) :
    let M : ℝ := Fintype.card m
    let N : ℝ := Fintype.card n
    let C : ℝ := max 0 (2 * M * (Real.log (2 * M / δ) - 1))
    (∀ i, |x i| ≤ (1 + M + N) * (max 0 (regPot A δ x y + C) / M)) ∧
    (∀ j, |y j| ≤ N * (max 0 (regPot A δ x y + C) / M)) := by
  intro M N C
  have hM : 0 < M := Nat.cast_pos.mpr hm
  have hN : 0 < N := Nat.cast_pos.mpr hn
  obtain ⟨i_max, -, hi_max⟩ := Finset.exists_max_image Finset.univ x (Finset.card_pos.mp hm)
  obtain ⟨j_max, -, hj_max⟩ := Finset.exists_max_image Finset.univ y (Finset.card_pos.mp hn)
  set xm := x i_max
  set ym := y j_max
  set U := xm + ym
  set D := U - ((∑ i : m, x i) / M + (∑ j : n, y j) / N)
  obtain ⟨hxbar_le, hx_sp0⟩ := spread_and_avg_le hm fun i => hi_max i (Finset.mem_univ i)
  obtain ⟨hybar_le, hy_sp0⟩ := spread_and_avg_le hn fun j => hj_max j (Finset.mem_univ j)
  have hx_sp : ∀ i : m, xm - x i ≤ M * D := fun i => by nlinarith [hx_sp0 i]
  have hy_sp : ∀ j : n, ym - y j ≤ N * D := fun j => by nlinarith [hy_sp0 j]
  have hexp_ge : δ * Real.exp U ≤ ∑ i : m, ∑ j : n, (A i j + δ) * Real.exp (x i + y j) := by
    have h1 := Finset.single_le_sum (f := fun j => (A i_max j + δ) * Real.exp (x i_max + y j))
      (fun j _ => mul_nonneg (add_nonneg (hA i_max j) hδ.le) (Real.exp_pos _).le)
      (Finset.mem_univ j_max)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j : n, (A i j + δ) * Real.exp (x i + y j))
      (fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (add_nonneg (hA i j) hδ.le) (Real.exp_pos _).le) (Finset.mem_univ i_max)
    nlinarith [hA i_max j_max, Real.exp_pos U]
  have hpot_ge : (δ * Real.exp U - M * U) + M * D ≤ regPot A δ x y := by
    rw [regPot_eq_sum]
    have hlin : (∑ i : m, x i) + (M / N) * ∑ j : n, y j = M * U - M * D := by
      simp only [D]
      field_simp [hM.ne', hN.ne']
      ring
    linarith
  have habs_ge : M * |U| - C ≤ δ * Real.exp U - M * U := by
    rcases le_total U 0 with hU | hU
    · rw [abs_of_nonpos hU]
      nlinarith [Real.exp_pos U, le_max_left (0 : ℝ) (2 * M * (Real.log (2 * M / δ) - 1))]
    · rw [abs_of_nonneg hU]
      have hlog := Real.add_one_le_exp (U - Real.log (2 * M / δ))
      rw [Real.exp_sub, Real.exp_log (div_pos (by positivity) hδ)] at hlog
      have hrhs : 2 * M * (Real.exp U / (2 * M / δ)) = δ * Real.exp U := by
        field_simp [hM.ne', hδ.ne']
      linarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * M by positivity),
        le_max_right (0 : ℝ) (2 * M * (Real.log (2 * M / δ) - 1))]
  set K := max 0 (regPot A δ x y + C) / M
  have hUD : |U| + D ≤ K := (le_div_iff₀ hM).mpr <| by
    linarith [le_max_right (0 : ℝ) (regPot A δ x y + C)]
  have hU_abs := abs_le.mp (show |U| ≤ K by linarith)
  have hym_nonneg : 0 ≤ ym := hy0 ▸ hj_max j₀ (Finset.mem_univ j₀)
  refine ⟨fun i => abs_le.mpr ⟨?_, ?_⟩, fun j => abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith [hx_sp i, hy_sp j₀, hM.le, hN.le, abs_nonneg U]
  · nlinarith [hi_max i (Finset.mem_univ i), hM.le, hN.le, abs_nonneg U]
  · nlinarith [hy_sp j, hN.le, abs_nonneg U]
  · nlinarith [hj_max j (Finset.mem_univ j), hy_sp j₀, hN.le, abs_nonneg U]

private lemma exists_globalMin_regPot {m n : Type*} [Fintype m] [Fintype n]
    (hm : 0 < Fintype.card m) (hn : 0 < Fintype.card n)
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x : m → ℝ) (y : n → ℝ), ∀ x' y', regPot A δ x y ≤ regPot A δ x' y' := by
  classical
  obtain ⟨j₀, _⟩ := Finset.card_pos.mp hn
  let M : ℝ := Fintype.card m
  let N : ℝ := Fintype.card n
  let C : ℝ := max 0 (2 * M * (Real.log (2 * M / δ) - 1))
  let R : ℝ := (1 + M + N) * (max 0 (regPot A δ 0 0 + C) / M)
  have hMpos : 0 < M := Nat.cast_pos.mpr hm
  have hR0 : 0 ≤ R := mul_nonneg (by positivity) (div_nonneg (le_max_left _ _) hMpos.le)
  let S : Set ((m → ℝ) × (n → ℝ)) :=
    (Set.pi Set.univ fun _ => Set.Icc (-R) R) ×ˢ
      (Set.pi Set.univ fun j => if j = j₀ then {0} else Set.Icc (-R) R)
  have hS_compact : IsCompact S :=
    IsCompact.prod (isCompact_univ_pi fun _ => isCompact_Icc)
      (isCompact_univ_pi fun _ => by
        split_ifs
        exacts [isCompact_singleton, isCompact_Icc])
  have h0_mem : ((0 : m → ℝ), (0 : n → ℝ)) ∈ S :=
    ⟨fun _ _ => ⟨neg_nonpos.mpr hR0, hR0⟩, fun _ _ => by
      dsimp only
      split_ifs
      exacts [Set.mem_singleton 0, ⟨neg_nonpos.mpr hR0, hR0⟩]⟩
  have hcont : Continuous (fun p : (m → ℝ) × (n → ℝ) => regPot A δ p.1 p.2) :=
    ((((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul (Real.continuous_exp.comp
          (((continuous_apply i).comp continuous_fst).add
            ((continuous_apply j).comp continuous_snd)))).sub
      (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst)).sub
      (continuous_const.mul (continuous_finsetSum _ fun j _ =>
        (continuous_apply j).comp continuous_snd)))).congr fun p => (regPot_eq_sum A δ p.1 p.2).symm
  obtain ⟨⟨x, y⟩, -, hxy_min⟩ := hS_compact.exists_isMinOn ⟨(0, 0), h0_mem⟩ hcont.continuousOn
  refine ⟨x, y, fun x' y' => ?_⟩
  let x₁ : m → ℝ := fun i => x' i + y' j₀
  let y₁ : n → ℝ := fun j => y' j - y' j₀
  rw [← regPot_shift hn A δ x' y' (y' j₀)]
  by_cases hle0 : regPot A δ x₁ y₁ ≤ regPot A δ 0 0
  · refine isMinOn_iff.mp hxy_min (x₁, y₁) ?_
    have hbounds := regPot_coercive_bound hm hn hA hδ j₀ x₁ y₁ (sub_self (y' j₀))
    have hmax_le : max 0 (regPot A δ x₁ y₁ + C) / M ≤ max 0 (regPot A δ 0 0 + C) / M :=
      div_le_div_of_nonneg_right (max_le_max_left 0 (by linarith)) hMpos.le
    refine ⟨fun i _ => abs_le.mp ((hbounds.1 i).trans
      (mul_le_mul_of_nonneg_left hmax_le (by positivity))), fun j _ => ?_⟩
    dsimp only
    split_ifs with hj
    · exact hj ▸ Set.mem_singleton_iff.mpr (sub_self _)
    · exact abs_le.mp ((hbounds.2 j).trans
        ((mul_le_mul_of_nonneg_left hmax_le (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (le_max_left _ _) hMpos.le))))
  · exact (isMinOn_iff.mp hxy_min (0, 0) h0_mem).trans (le_of_not_ge hle0)

private lemma eq_of_exp_linear_min {f : ℝ → ℝ} {c r : ℝ} (hmin : ∀ t, f 0 ≤ f t)
    (heq : ∀ t, f t = f 0 + c * (Real.exp t - 1) - r * t) : c = r := by
  have h1 : HasDerivAt (fun t : ℝ => f 0 + c * (Real.exp t - 1) - r * t)
      (0 + c * (Real.exp 0 - 0) - r * 1) 0 :=
    ((hasDerivAt_const 0 (f 0)).add
      (((Real.hasDerivAt_exp 0).sub (hasDerivAt_const 0 1)).const_mul c)).sub
      ((hasDerivAt_id 0).const_mul r)
  simp only [Real.exp_zero, sub_zero, mul_one, zero_add] at h1
  have hloc : IsLocalMin f 0 := Filter.Eventually.of_forall hmin
  linarith [hloc.hasDerivAt_eq_zero (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall heq))]

private lemma sum_update_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (i₀ : ι) (t : ℝ) :
    (∑ i : ι, Function.update v i₀ (v i₀ + t) i) - (∑ i : ι, v i) = t := by
  rw [← Finset.sum_sub_distrib]
  have h : ∀ i : ι, Function.update v i₀ (v i₀ + t) i - v i = if i = i₀ then t else 0 := fun i =>
    by
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self, add_sub_cancel_left, ↓reduceIte]
      · simp only [Function.update_of_ne hi, sub_self, ite_eq_right hi]
  simp_rw [h]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_exp_update_sub {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (B : α → β → ℝ) (x : α → ℝ) (y : β → ℝ) (a₀ : α) (t : ℝ) :
    (∑ a : α, ∑ b : β, B a b * Real.exp (Function.update x a₀ (x a₀ + t) a + y b)) -
    (∑ a : α, ∑ b : β, B a b * Real.exp (x a + y b)) =
    (∑ b : β, B a₀ b * Real.exp (x a₀ + y b)) * (Real.exp t - 1) := by
  rw [← Finset.sum_sub_distrib]
  have h : ∀ a : α,
      (∑ b : β, B a b * Real.exp (Function.update x a₀ (x a₀ + t) a + y b)) -
      (∑ b : β, B a b * Real.exp (x a + y b)) =
      if a = a₀ then (∑ b : β, B a₀ b * Real.exp (x a₀ + y b)) * (Real.exp t - 1) else 0 := by
    intro a
    by_cases ha : a = a₀
    · subst ha
      rw [ite_eq_left rfl, Function.update_self, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show x a + t + y b = (x a + y b) + t by ring, Real.exp_add]
      ring
    · rw [ite_eq_right ha, Function.update_of_ne ha, sub_self]
  simp_rw [h]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma regPot_row_sum_eq_one_of_min {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {δ : ℝ} {x : m → ℝ} {y : n → ℝ}
    (hmin : ∀ x' y', regPot A δ x y ≤ regPot A δ x' y') (i₀ : m) :
    ∑ j : n, (A i₀ j + δ) * Real.exp (x i₀ + y j) = 1 := by
  classical
  have hupd0 : Function.update x i₀ (x i₀ + 0) = x := by rw [add_zero, Function.update_eq_self]
  refine eq_of_exp_linear_min (f := fun t => regPot A δ (Function.update x i₀ (x i₀ + t)) y)
    (fun t => hupd0.symm ▸ hmin _ _) fun t => ?_
  rw [hupd0, regPot_eq_sum, regPot_eq_sum]
  linarith [sum_exp_update_sub (fun i j => A i j + δ) x y i₀ t, sum_update_sub_eq x i₀ t]

private lemma regPot_col_sum_eq_div_of_min {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {δ : ℝ} {x : m → ℝ} {y : n → ℝ}
    (hmin : ∀ x' y', regPot A δ x y ≤ regPot A δ x' y') (j₀ : n) :
    ∑ i : m, (A i j₀ + δ) * Real.exp (x i + y j₀) = (Fintype.card m : ℝ) / Fintype.card n := by
  classical
  have hupd0 : Function.update y j₀ (y j₀ + 0) = y := by rw [add_zero, Function.update_eq_self]
  refine eq_of_exp_linear_min (f := fun t => regPot A δ x (Function.update y j₀ (y j₀ + t)))
    (fun t => hupd0.symm ▸ hmin _ _) fun t => ?_
  rw [hupd0, regPot_eq_sum, regPot_eq_sum]
  have h1 := sum_exp_update_sub (fun j i => A i j + δ) y x j₀ t
  simp_rw [add_comm (Function.update y j₀ (y j₀ + t) _) (x _), add_comm (y _) (x _)] at h1
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => (A i j + δ) * Real.exp (x i + y j))]
  have h2 := congrArg (((Fintype.card m : ℝ) / Fintype.card n) * ·) (sum_update_sub_eq y j₀ t)
  simp only [mul_sub] at h2
  linarith

/-! ### Main scaling theorems -/

/-- **Matrix scaling theorem** ([RothblumSchneider1989, Theorem 3]; [DvirSarafWigderson2014,
Theorem 2.3]): every nonnegative real `m × n` matrix `A` satisfying Property-S admits, for every
`ε > 0`, a positive scaling `A'` with row sums `≤ 1 + ε` and column sums `≥ |m| / |n| - ε`. -/
theorem exists_scaling_of_propertyS {m n : Type*} [Fintype m] [Fintype n]
    (hm : 0 < Fintype.card m) (hn : 0 < Fintype.card n)
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hS : HasPropertyS A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A' : Matrix m n ℝ,
      IsRowColScaling A A' ∧
      (∀ i : m, ∑ j : n, A' i j ≤ 1 + ε) ∧
      (∀ j : n, (Fintype.card m : ℝ) / Fintype.card n - ε ≤ ∑ i : m, A' i j) := by
  obtain ⟨W, hW0, hWsupp, hWrow, hWcol⟩ := (hasPropertyS_iff_exists_balanced_support hm hn A).mp hS
  obtain ⟨B, hB⟩ := scalingPot_bddBelow hA hW0 hWsupp hWrow hWcol
  let S : Set ℝ := Set.range (Function.uncurry (scalingPot A))
  obtain ⟨_, ⟨⟨x₀, y₀⟩, rfl⟩, hx₀⟩ :=
    exists_lt_of_csInf_lt (show S.Nonempty from ⟨scalingPot A 0 0, (0, 0), rfl⟩)
      (show sInf S < sInf S + ε / 2 by linarith)
  have hE0_pos : 0 < expEnergy x₀ y₀ := by
    obtain ⟨i₀, _⟩ := Finset.card_pos.mp hm
    obtain ⟨j₀, _⟩ := Finset.card_pos.mp hn
    have h1 := Finset.single_le_sum (f := fun j => Real.exp (x₀ i₀ + y₀ j))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j₀)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j : n, Real.exp (x₀ i + y₀ j))
      (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (Real.exp_pos _) (h1.trans h2)
  let δ : ℝ := (ε / 2) / expEnergy x₀ y₀
  have hδ : 0 < δ := div_pos (half_pos hε) hE0_pos
  obtain ⟨x, y, hmin⟩ := exists_globalMin_regPot hm hn hA hδ
  have hδE_lt : δ * expEnergy x y < ε := by
    have hL : sInf S ≤ scalingPot A x y :=
      csInf_le ⟨B, by
        rintro _ ⟨⟨x', y'⟩, rfl⟩
        exact hB x' y'⟩ ⟨(x, y), rfl⟩
    have hreg : regPot A δ x y ≤ regPot A δ x₀ y₀ := hmin x₀ y₀
    have hδE0 : δ * expEnergy x₀ y₀ = ε / 2 := div_mul_cancel₀ (ε / 2) hE0_pos.ne'
    simp only [Function.uncurry] at hx₀
    simp only [regPot] at hreg
    linarith
  let A' : Matrix m n ℝ := scaleMatrix A (fun i => Real.exp (x i)) (fun j => Real.exp (y j))
  have hA'_eq : ∀ i j, A' i j = A i j * Real.exp (x i + y j) := fun i j => by
    simp only [A', scaleMatrix_apply, Real.exp_add]
    ring
  refine ⟨A', ⟨fun i => Real.exp (x i), fun j => Real.exp (y j),
    fun _ => Real.exp_pos _, fun _ => Real.exp_pos _, fun _ _ => rfl⟩, fun i => ?_, fun j => ?_⟩
  · have hle : ∑ j : n, A' i j ≤ ∑ j : n, (A i j + δ) * Real.exp (x i + y j) :=
      Finset.sum_le_sum fun j _ => by
        rw [hA'_eq i j]
        nlinarith [Real.exp_pos (x i + y j)]
    linarith [regPot_row_sum_eq_one_of_min hmin i]
  · have hsplit : ∑ i : m, (A i j + δ) * Real.exp (x i + y j) =
        (∑ i : m, A' i j) + δ * ∑ i : m, Real.exp (x i + y j) := by
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hA'_eq]
    have hcol_le_E : ∑ i : m, Real.exp (x i + y j) ≤ expEnergy x y := by
      rw [expEnergy, Finset.sum_comm]
      exact Finset.single_le_sum (f := fun j' => ∑ i : m, Real.exp (x i + y j'))
        (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)
    linarith [regPot_col_sum_eq_div_of_min hmin j, mul_le_mul_of_nonneg_left hcol_le_E hδ.le]

/-- **`ℓ₂`-norm matrix scaling corollary** ([BarakDvirWigdersonYehudayoff2011];
[DvirSarafWigderson2014, Corollary 2.4]): every real `m × n` matrix `A` satisfying Property-S
admits, for every `ε > 0`, a positive scaling `A'` with row squared `ℓ₂` norms `≤ 1 + ε` and
column squared `ℓ₂` norms `≥ |m| / |n| - ε`. -/
theorem exists_l2_scaling_of_propertyS {m n : Type*} [Fintype m] [Fintype n]
    (hm : 0 < Fintype.card m) (hn : 0 < Fintype.card n)
    {A : Matrix m n ℝ} (hS : HasPropertyS A) {ε : ℝ} (hε : 0 < ε) :
    ∃ A' : Matrix m n ℝ,
      IsRowColScaling A A' ∧
      (∀ i : m, ∑ j : n, A' i j ^ 2 ≤ 1 + ε) ∧
      (∀ j : n, (Fintype.card m : ℝ) / Fintype.card n - ε ≤ ∑ i : m, A' i j ^ 2) := by
  let B : Matrix m n ℝ := Matrix.of fun i j => A i j ^ 2
  have hBS : HasPropertyS B :=
    (hasPropertyS_congr_support fun i j => by simp only [B, Matrix.of_apply, sq_eq_zero_iff]).mp hS
  obtain ⟨B', ⟨r, c, hr, hc, hB'⟩, hrow, hcol⟩ :=
    exists_scaling_of_propertyS hm hn (fun _ _ => sq_nonneg _) hBS hε
  let A' : Matrix m n ℝ := scaleMatrix A (fun i => Real.sqrt (r i)) (fun j => Real.sqrt (c j))
  have hsq : ∀ i j, A' i j ^ 2 = B' i j := fun i j => by
    simp only [A', scaleMatrix_apply, hB' i j]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hr i).le, Real.sq_sqrt (hc j).le]
  refine ⟨A', ⟨fun i => Real.sqrt (r i), fun j => Real.sqrt (c j),
    fun i => Real.sqrt_pos.mpr (hr i), fun j => Real.sqrt_pos.mpr (hc j), fun _ _ => rfl⟩,
    fun i => ?_, fun j => ?_⟩
  · simp_rw [hsq i]
    exact hrow i
  · simp_rw [hsq _ j]
    exact hcol j

/-! ### Non-vacuity witness -/

private example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∨ j = 0 then 1 else 0
    HasPropertyS A ∧
    (∃ A', IsRowColScaling A A' ∧
      (∀ i, ∑ j, A' i j ≤ 1 + (1 / 10 : ℝ)) ∧
      (∀ j, (2 : ℝ) / 2 - (1 / 10 : ℝ) ≤ ∑ i, A' i j)) ∧
    (∃ A', IsRowColScaling A A' ∧
      (∀ i, ∑ j, A' i j ^ 2 ≤ 1 + (1 / 10 : ℝ)) ∧
      (∀ j, (2 : ℝ) / 2 - (1 / 10 : ℝ) ≤ ∑ i, A' i j ^ 2)) := by
  intro A
  have hm : 0 < Fintype.card (Fin 2) := by decide
  have hS : HasPropertyS A := by
    rw [hasPropertyS_iff_exists_balanced_support hm hm]
    refine ⟨Matrix.of fun i j => if i ≠ j then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [Matrix.of_apply]
      split_ifs <;> norm_num
    · intro i j h0
      fin_cases i <;> fin_cases j <;> simp_all [A]
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_two]
    · intro j
      fin_cases j <;> simp [Fin.sum_univ_two]
  have hA : ∀ i j, 0 ≤ A i j := fun i j => by
    simp only [A, Matrix.of_apply]
    split_ifs <;> norm_num
  have h1 := exists_scaling_of_propertyS hm hm hA hS (ε := 1 / 10) (by norm_num)
  have h2 := exists_l2_scaling_of_propertyS hm hm hS (ε := 1 / 10) (by norm_num)
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using And.intro hS (And.intro h1 h2)

end Cslib.LinearAlgebra.MatrixScaling
