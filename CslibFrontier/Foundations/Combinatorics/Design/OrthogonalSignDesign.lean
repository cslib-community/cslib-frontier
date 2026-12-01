/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Foundations.Combinatorics.Design.ReedSolomon
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sign-Orthogonal Matrices and Designs from Finite Affine Planes

This module develops sign-orthogonal `{0, 1, -1}` matrices (`IsSignOrthogonalMatrix`), their
row-normalized unitaries (`normalizedRowMatrix`), and two explicit geometric constructions of
pairwise orthogonal `{0, 1, -1}`-vectors whose supports form combinatorial `(ℓ, p)`-designs:

1. **Paired-lines construction**: over any finite field `F` equipped with an equipartition
   `Equipartition F` (`|F| = q` even, in particular `GaloisField 2 n`), the `q ^ 2 / 2` vectors
   `pairedLinesVec` supported on parallel line pairs in `F × F` are pairwise orthogonal and their
   supports form a `(2q, 4)`-design (`isDesign_pairedLinesSupport`).
2. **Punctured-plane all-rows construction**: over any finite field `F` of odd cardinality `q`
   with a half-set `Q ⊆ Fˣ` (`Q ∩ (-Q) = ∅`, `Q ∪ (-Q) = Fˣ`), the `q ^ 2 - 1` vectors
   `allRowsVec` on `(F × F) \ {(0, 0)}` are pairwise orthogonal, their supports form a
   `(q, 2)`-design (`isDesign_allRowsSupport`), and their row-normalized matrix forms a full
   `(q ^ 2 - 1) × (q ^ 2 - 1)` unitary (`allRowsUnitary`).

## Main definitions

* `rowSupport`, `IsSignOrthogonalMatrix`, `normalizedRowMatrix`: row-support and unitary
  normalization of pairwise orthogonal `{0, 1, -1}`-matrices.
* `Equipartition`, `pairedLinesVec`, `pairedLinesSupport`, `isDesign_pairedLinesSupport`:
  paired-lines
  orthogonal family and `(2q, 4)`-design.
* `OddFieldHalfSet`, `PuncturedPlane`, `AllRowsIndex`, `allRowsVec`, `isDesign_allRowsSupport`,
  `allRowsMatrix`, `allRowsUnitary`: full-rank `(q ^ 2 - 1) × (q ^ 2 - 1)` sign-orthogonal matrix
  and `(q, 2)`-design over odd finite fields.

## Main results

* `pairedLinesVec_orthogonal`, `card_pairedLinesSupport`, `card_pairedLinesSupport_inter_le`,
  `exists_pairedLines_design_gf2`.
* `oddFieldHalfSetOfOdd`, `allRowsVec_orthogonal`, `card_allRowsSupport`,
  `allRowsVec_inter_and_orthogonal`, `allRowsMatrix_isSignOrthogonal`.
-/

public section

namespace Cslib

open Finset Matrix
open scoped BigOperators

/-- Support `S(A, i) = {j | A_{i,j} ≠ 0}` of row `i` of a matrix `A`. -/
@[expose] def rowSupport {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℤ) (i : ι) : Finset ι :=
  Finset.univ.filter fun j => A i j ≠ 0

theorem mem_rowSupport {ι : Type*} [Fintype ι] (A : Matrix ι ι ℤ) (i j : ι) :
    j ∈ rowSupport A i ↔ A i j ≠ 0 := by
  simp [rowSupport]

/-- An `N × N` matrix `A` with entries in `{0, 1, -1}` whose rows are nonzero and pairwise
orthogonal. -/
structure IsSignOrthogonalMatrix {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℤ) : Prop where
  /-- Every entry lies in `{0, 1, -1}`. -/
  entries : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1
  /-- Every row has nonempty support (needed to scale by `1 / √|S(A, i)|`). -/
  row_nonempty : ∀ i, (rowSupport A i).Nonempty
  /-- Distinct rows are pairwise orthogonal. -/
  rows_orthogonal : ∀ i j, i ≠ j → ∑ k, A i k * A j k = 0

/-- Row-normalized matrix `Ā` obtained by scaling row `i` of `A` by `1 / √|S(A, i)|`,
shown to be unitary. -/
noncomputable def normalizedRowMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (hA : IsSignOrthogonalMatrix A) : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.of fun i j => ((A i j : ℝ) / Real.sqrt (#(rowSupport A i) : ℝ) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm_star : ∀ k,
        (Matrix.of fun i j => ((A i j : ℝ) / Real.sqrt (#(rowSupport A i) : ℝ) : ℂ)) i k *
          star (Matrix.of fun i j => ((A i j : ℝ) / Real.sqrt (#(rowSupport A i) : ℝ) : ℂ)) k j =
        (((A i k : ℝ) * (A j k : ℝ) /
          (Real.sqrt (#(rowSupport A i) : ℝ) * Real.sqrt (#(rowSupport A j) : ℝ)) : ℝ) : ℂ) := by
      intro k
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.of_apply, RCLike.star_def, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal]
      push_cast
      ring
    simp_rw [hterm_star]
    rw [← Complex.ofReal_sum, ← Finset.sum_div]
    by_cases hij : i = j
    · subst hij
      have hcard_pos : (0 : ℝ) < (#(rowSupport A i) : ℝ) := by
        exact_mod_cast (hA.row_nonempty i).card_pos
      have hsum_sq : ∑ k, (A i k : ℝ) * (A i k : ℝ) = (#(rowSupport A i) : ℝ) := by
        have hterm : ∀ k, (A i k : ℝ) * (A i k : ℝ) = if k ∈ rowSupport A i then 1 else 0 := by
          intro k
          rcases hA.entries i k with h0 | h1 | hm1
          · simp [mem_rowSupport, h0]
          · simp [mem_rowSupport, h1]
          · simp [mem_rowSupport, hm1]
        simp_rw [hterm]
        simp
      rw [ite_eq_left rfl, hsum_sq, Real.mul_self_sqrt hcard_pos.le,
        div_self hcard_pos.ne', Complex.ofReal_one]
    · have horth : ∑ k, (A i k : ℝ) * (A j k : ℝ) = 0 := by
        exact_mod_cast hA.rows_orthogonal i j hij
      rw [ite_eq_right hij, horth, zero_div, Complex.ofReal_zero]⟩

theorem normalizedRowMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (hA : IsSignOrthogonalMatrix A) (i j : ι) :
    (normalizedRowMatrix A hA : Matrix ι ι ℂ) i j =
      ((A i j : ℝ) / Real.sqrt (#(rowSupport A i) : ℝ) : ℂ) := by
  rfl


/-! ### The Paired-Lines Construction -/

section PairedLines

/-- An equipartition `(B₁, B₂)` of a finite type `F` together with a bijection `φ : B₁ ≃ B₂`. -/
structure Equipartition (F : Type*) [Fintype F] [DecidableEq F] where
  /-- First half of the partition. -/
  first : Finset F
  /-- Second half of the partition. -/
  second : Finset F
  /-- The two halves are disjoint. -/
  disjoint : Disjoint first second
  /-- The two halves cover all of `F`. -/
  union_eq_univ : first ∪ second = Finset.univ
  /-- Bijection pairing elements of `first` with elements of `second`. -/
  bij : first ≃ second

theorem Equipartition.card_first_eq_second {F : Type*} [Fintype F] [DecidableEq F]
    (P : Equipartition F) : #P.first = #P.second := by
  have h := Fintype.card_congr P.bij
  simpa using h

theorem Equipartition.two_mul_card_first {F : Type*} [Fintype F] [DecidableEq F]
    (P : Equipartition F) : 2 * #P.first = Fintype.card F := by
  have h := Finset.card_union_of_disjoint P.disjoint
  rw [P.union_eq_univ, Finset.card_univ, ← P.card_first_eq_second] at h
  omega

theorem Equipartition.ne_bij {F : Type*} [Fintype F] [DecidableEq F]
    (P : Equipartition F) (b : P.first) : (b : F) ≠ (P.bij b : F) := by
  intro h
  have hmem : (b : F) ∈ P.second := h ▸ (P.bij b).property
  exact Finset.disjoint_left.mp P.disjoint b.property hmem

/-- Every finite type of even cardinality admits an equipartition. -/
noncomputable def equipartitionOfEven {α : Type*} [Fintype α] [DecidableEq α]
    (h : Even (Fintype.card α)) : Equipartition α := by
  let m : ℕ := Fintype.card α / 2
  have hm : Fintype.card α = m + m := by
    obtain ⟨k, hk⟩ := h
    omega
  let e : α ≃ Fin (m + m) := Fintype.equivFinOfCardEq hm
  let B₁ : Finset α := Finset.univ.filter fun x => (e x).val < m
  let B₂ : Finset α := Finset.univ.filter fun x => m ≤ (e x).val
  have hdisj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_filter]
    intro x _ hx1 hx2
    omega
  have hunion : B₁ ∪ B₂ = Finset.univ := by
    ext x
    simp only [B₁, B₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (lt_or_ge (e x).val m)
  have hcard1 : #B₁ = m := by
    have hbij :
        Finset.card B₁ = Finset.card (Finset.univ.filter fun i : Fin (m + m) => i.val < m) := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ h12
        exact e.injective h12
      · intro i hi
        refine ⟨e.symm i, ?_, by simp⟩
        simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact (Finset.mem_filter.mp hi).2
    rw [hbij]
    have hfin : (Finset.univ.filter fun i : Fin (m + m) => i.val < m).card =
        (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h12 => Fin.ext (by simpa [Fin.ext_iff] using h12))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    simpa using hfin
  have hcard2 : #B₂ = m := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, hm, hcard1] at hu
    omega
  exact
    { first := B₁
      second := B₂
      disjoint := hdisj
      union_eq_univ := hunion
      bij := Fintype.equivOfCardEq (by simp [hcard1, hcard2]) }

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The paired-lines vector `v_{a, b}` on `𝔽_q × 𝔽_q`: `-1` on the line `y = ax + b`, `+1` on
the line `y = ax + φ(b)`, and `0` elsewhere. -/
@[expose] def pairedLinesVec (P : Equipartition F) (a : F) (b : P.first) (p : F × F) : ℤ :=
  if p.2 = a * p.1 + b.val then -1
  else if p.2 = a * p.1 + (P.bij b).val then 1
  else 0

theorem pairedLinesVec_entries (P : Equipartition F) (a : F) (b : P.first) (p : F × F) :
    pairedLinesVec P a b p = 0 ∨ pairedLinesVec P a b p = 1 ∨ pairedLinesVec P a b p = -1 := by
  unfold pairedLinesVec
  split_ifs <;> simp

/-- Support of `v_{a, b}` in `𝔽_q × 𝔽_q`. -/
def pairedLinesSupport (P : Equipartition F) (a : F) (b : P.first) : Finset (F × F) :=
  Finset.univ.filter fun p => pairedLinesVec P a b p ≠ 0

theorem mem_pairedLinesSupport (P : Equipartition F) (a : F) (b : P.first) (p : F × F) :
    p ∈ pairedLinesSupport P a b ↔ p.2 = a * p.1 + b.val ∨ p.2 = a * p.1 + (P.bij b).val := by
  unfold pairedLinesSupport pairedLinesVec
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h1 h2
  · exact ⟨fun _ => Or.inl h1, fun _ => by decide⟩
  · exact ⟨fun _ => Or.inr h2, fun _ => by decide⟩
  · simp [h1, h2]

theorem card_pairedLinesSupport (P : Equipartition F) (a : F) (b : P.first) :
    #(pairedLinesSupport P a b) = 2 * Fintype.card F := by
  let L₁ : Finset (F × F) := Finset.univ.image fun x : F => (x, a * x + b.val)
  let L₂ : Finset (F × F) := Finset.univ.image fun x : F => (x, a * x + (P.bij b).val)
  have hEq : pairedLinesSupport P a b = L₁ ∪ L₂ := by
    ext ⟨x, y⟩
    rw [mem_pairedLinesSupport, Finset.mem_union]
    simp only [L₁, L₂, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl ⟨x, rfl, rfl⟩
      · exact Or.inr ⟨x, rfl, rfl⟩
    · rintro (⟨x', rfl, rfl⟩ | ⟨x', rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hdisj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [L₁, L₂, Finset.mem_image, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with ⟨x₁, rfl⟩
    rcases hp2 with ⟨x₂, h2⟩
    have hx : x₂ = x₁ := congrArg Prod.fst h2
    have hy : a * x₂ + (P.bij b).val = a * x₁ + b.val := congrArg Prod.snd h2
    subst hx
    exact P.ne_bij b (add_left_cancel hy).symm
  have hcard1 : #L₁ = Fintype.card F := by
    rw [Finset.card_image_of_injective _ (fun x₁ x₂ h => congrArg Prod.fst h), Finset.card_univ]
  have hcard2 : #L₂ = Fintype.card F := by
    rw [Finset.card_image_of_injective _ (fun x₁ x₂ h => congrArg Prod.fst h), Finset.card_univ]
  rw [hEq, Finset.card_union_of_disjoint hdisj, hcard1, hcard2, two_mul]

/-- Unique intersection point of two non-parallel lines `y = ax + c` and `y = a'x + c'` over `F`. -/
private def lineInter (a a' c c' : F) : F × F :=
  ((c' - c) / (a - a'), a * ((c' - c) / (a - a')) + c)

omit [Fintype F] [DecidableEq F] in
private theorem lineInter_iff {a a' : F} (haa' : a ≠ a') (c c' : F) (p : F × F) :
    (p.2 = a * p.1 + c ∧ p.2 = a' * p.1 + c') ↔ p = lineInter a a' c c' := by
  have hne : a - a' ≠ 0 := sub_ne_zero.mpr haa'
  constructor
  · rintro ⟨h1, h2⟩
    have hx : (a - a') * p.1 = c' - c := by
      have : a * p.1 + c = a' * p.1 + c' := h1.symm.trans h2
      linear_combination this
    have hx' : p.1 = (c' - c) / (a - a') := (eq_div_iff_mul_eq hne).mpr (by rw [mul_comm]; exact hx)
    exact Prod.ext hx' (by simp [lineInter, h1, hx'])
  · rintro rfl
    refine ⟨rfl, ?_⟩
    simp only [lineInter]
    field_simp [hne]
    ring

/-- Paired-lines intersection bound:
distinct paired-lines vectors share either `0` (same slope) or `4` (distinct slopes) support
elements, and in particular at most `4`. -/
theorem card_pairedLinesSupport_inter_le (P : Equipartition F)
    {a a' : F} {b b' : P.first} (hne : (a, b) ≠ (a', b')) :
    #(pairedLinesSupport P a b ∩ pairedLinesSupport P a' b') ≤ 4 := by
  by_cases ha : a = a'
  · subst ha
    have hb : b ≠ b' := fun h => hne (by rw [h])
    have hempty : pairedLinesSupport P a b ∩ pairedLinesSupport P a b' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Finset.mem_inter, mem_pairedLinesSupport, mem_pairedLinesSupport] at hp
      rcases hp with ⟨h1 | h1, h2 | h2⟩
      · exact hb (Subtype.ext (add_left_cancel (h1.symm.trans h2)))
      · exact P.ne_bij b' (by
          have heq : (b : F) = (P.bij b' : F) := add_left_cancel (h1.symm.trans h2)
          have hmem : (b : F) ∈ P.second := heq ▸ (P.bij b').property
          exact (Finset.disjoint_left.mp P.disjoint b.property hmem).elim)
      · exact (Finset.disjoint_left.mp P.disjoint b'.property
          ((add_left_cancel (h1.symm.trans h2)).symm ▸ (P.bij b).property)).elim
      · exact hb (P.bij.injective (Subtype.ext (add_left_cancel (h1.symm.trans h2))))
    rw [hempty]
    simp
  · let p1 := lineInter a a' b.val b'.val
    let p2 := lineInter a a' (P.bij b).val b'.val
    let p3 := lineInter a a' b.val (P.bij b').val
    let p4 := lineInter a a' (P.bij b).val (P.bij b').val
    have hsub : pairedLinesSupport P a b ∩ pairedLinesSupport P a' b' ⊆ {p1, p2, p3, p4} := by
      intro p hp
      rw [Finset.mem_inter, mem_pairedLinesSupport, mem_pairedLinesSupport] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hp with ⟨h1 | h1, h2 | h2⟩
      · exact Or.inl ((lineInter_iff ha b.val b'.val p).mp ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ((lineInter_iff ha b.val (P.bij b').val p).mp ⟨h1, h2⟩)))
      · exact Or.inr (Or.inl ((lineInter_iff ha (P.bij b).val b'.val p).mp ⟨h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr
          ((lineInter_iff ha (P.bij b).val (P.bij b').val p).mp ⟨h1, h2⟩)))
    exact (Finset.card_le_card hsub).trans (by
      calc #({p1, p2, p3, p4} : Finset (F × F))
          ≤ #({p2, p3, p4} : Finset (F × F)) + 1 := Finset.card_insert_le _ _
        _ ≤ #({p3, p4} : Finset (F × F)) + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ #({p4} : Finset (F × F)) + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp)

/-- Paired-lines orthogonality:
distinct paired-lines vectors are pairwise orthogonal over `ℤ`. -/
theorem pairedLinesVec_orthogonal (P : Equipartition F)
    {a a' : F} {b b' : P.first} (hne : (a, b) ≠ (a', b')) :
    ∑ p : F × F, pairedLinesVec P a b p * pairedLinesVec P a' b' p = 0 := by
  by_cases ha : a = a'
  · subst ha
    have hb : b ≠ b' := fun h => hne (by rw [h])
    refine Finset.sum_eq_zero fun p _ => ?_
    unfold pairedLinesVec
    by_cases h1 : p.2 = a * p.1 + b.val
    · rw [ite_eq_left h1]
      split_ifs with h2 h3
      · exact (hb (Subtype.ext (add_left_cancel (h1.symm.trans h2)))).elim
      · exact (Finset.disjoint_left.mp P.disjoint b.property
          ((add_left_cancel (h1.symm.trans h3)) ▸ (P.bij b').property)).elim
      · ring
    · rw [ite_eq_right h1]
      by_cases h4 : p.2 = a * p.1 + (P.bij b).val
      · rw [ite_eq_left h4]
        split_ifs with h5 h6
        · exact (Finset.disjoint_left.mp P.disjoint b'.property
            ((add_left_cancel (h4.symm.trans h5)).symm ▸ (P.bij b).property)).elim
        · exact (hb (P.bij.injective (Subtype.ext (add_left_cancel (h4.symm.trans h6))))).elim
        · ring
      · rw [ite_eq_right h4, zero_mul]
  · let p1 := lineInter a a' b.val b'.val
    let p2 := lineInter a a' (P.bij b).val b'.val
    let p3 := lineInter a a' b.val (P.bij b').val
    let p4 := lineInter a a' (P.bij b).val (P.bij b').val
    have hp1 : p1.2 = a * p1.1 + b.val ∧ p1.2 = a' * p1.1 + b'.val :=
      (lineInter_iff ha b.val b'.val p1).mpr rfl
    have hp2 : p2.2 = a * p2.1 + (P.bij b).val ∧ p2.2 = a' * p2.1 + b'.val :=
      (lineInter_iff ha (P.bij b).val b'.val p2).mpr rfl
    have hp3 : p3.2 = a * p3.1 + b.val ∧ p3.2 = a' * p3.1 + (P.bij b').val :=
      (lineInter_iff ha b.val (P.bij b').val p3).mpr rfl
    have hp4 : p4.2 = a * p4.1 + (P.bij b).val ∧ p4.2 = a' * p4.1 + (P.bij b').val :=
      (lineInter_iff ha (P.bij b).val (P.bij b').val p4).mpr rfl
    have h12 : p1 ≠ p2 := fun h =>
      P.ne_bij b (add_left_cancel (hp1.1.symm.trans (h ▸ hp2.1)))
    have h13 : p1 ≠ p3 := fun h =>
      P.ne_bij b' (add_left_cancel (hp1.2.symm.trans (h ▸ hp3.2)))
    have h14 : p1 ≠ p4 := fun h =>
      P.ne_bij b (add_left_cancel (hp1.1.symm.trans (h ▸ hp4.1)))
    have h23 : p2 ≠ p3 := fun h =>
      P.ne_bij b (add_left_cancel (hp2.1.symm.trans (h ▸ hp3.1))).symm
    have h24 : p2 ≠ p4 := fun h =>
      P.ne_bij b' (add_left_cancel (hp2.2.symm.trans (h ▸ hp4.2)))
    have h34 : p3 ≠ p4 := fun h =>
      P.ne_bij b (add_left_cancel (hp3.1.symm.trans (h ▸ hp4.1)))
    have hsupp :
        ∀ p ∈ (Finset.univ : Finset (F × F)),
          p ∉ ({p1, p2, p3, p4} : Finset (F × F)) →
          pairedLinesVec P a b p * pairedLinesVec P a' b' p = 0 := by
      intro p _ hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      unfold pairedLinesVec
      by_cases c1 : p.2 = a * p.1 + b.val
      · rw [ite_eq_left c1]
        split_ifs with c2 c3
        · exact (hp.1 ((lineInter_iff ha b.val b'.val p).mp ⟨c1, c2⟩)).elim
        · exact (hp.2.2.1 ((lineInter_iff ha b.val (P.bij b').val p).mp ⟨c1, c3⟩)).elim
        · ring
      · rw [ite_eq_right c1]
        by_cases c4 : p.2 = a * p.1 + (P.bij b).val
        · rw [ite_eq_left c4]
          split_ifs with c5 c6
          · exact (hp.2.1 ((lineInter_iff ha (P.bij b).val b'.val p).mp ⟨c4, c5⟩)).elim
          · exact (hp.2.2.2 ((lineInter_iff ha (P.bij b).val (P.bij b').val p).mp ⟨c4, c6⟩)).elim
          · ring
        · rw [ite_eq_right c4, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ ({p1, p2, p3, p4} : Finset (F × F))) hsupp]
    rw [Finset.sum_insert (by simp [h12, h13, h14]),
      Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_insert (by simp [h34]),
      Finset.sum_singleton]
    have hv1 : pairedLinesVec P a b p1 * pairedLinesVec P a' b' p1 = 1 := by
      rw [pairedLinesVec, pairedLinesVec, ite_eq_left hp1.1, ite_eq_left hp1.2]
      norm_num
    have hv2 : pairedLinesVec P a b p2 * pairedLinesVec P a' b' p2 = -1 := by
      have hne1 : p2.2 ≠ a * p2.1 + b.val := fun h =>
        P.ne_bij b (add_left_cancel (h.symm.trans hp2.1))
      rw [pairedLinesVec, pairedLinesVec, ite_eq_right hne1, ite_eq_left hp2.1, ite_eq_left hp2.2]
      norm_num
    have hv3 : pairedLinesVec P a b p3 * pairedLinesVec P a' b' p3 = -1 := by
      have hne2 : p3.2 ≠ a' * p3.1 + b'.val := fun h =>
        P.ne_bij b' (add_left_cancel (h.symm.trans hp3.2))
      rw [pairedLinesVec, pairedLinesVec, ite_eq_left hp3.1, ite_eq_right hne2, ite_eq_left hp3.2]
      norm_num
    have hv4 : pairedLinesVec P a b p4 * pairedLinesVec P a' b' p4 = 1 := by
      have hne1 : p4.2 ≠ a * p4.1 + b.val := fun h =>
        P.ne_bij b (add_left_cancel (h.symm.trans hp4.1))
      have hne2 : p4.2 ≠ a' * p4.1 + b'.val := fun h =>
        P.ne_bij b' (add_left_cancel (h.symm.trans hp4.2))
      rw [pairedLinesVec, pairedLinesVec, ite_eq_right hne1, ite_eq_left hp4.1,
        ite_eq_right hne2, ite_eq_left hp4.2]
      norm_num
    rw [hv1, hv2, hv3, hv4]
    norm_num

/-- The paired-lines supports form a foundational `(2q, 4)`-design (`Cslib.IsDesign`). -/
theorem isDesign_pairedLinesSupport (P : Equipartition F) :
    IsDesign (fun i : F × P.first => pairedLinesSupport P i.1 i.2) (2 * Fintype.card F) 4 :=
  ⟨fun i => card_pairedLinesSupport P i.1 i.2, fun _ _ hij =>
    card_pairedLinesSupport_inter_le P hij⟩

/-- Concrete instantiation for `𝔽_q = GaloisField 2 n` (`q = 2^n`, `n > 0`): there exists a
`(2q, 4)`-design with `q^2 / 2` blocks in a universe of size `q^2` arising from pairwise
orthogonal `{0, 1, -1}`-vectors. -/
theorem exists_pairedLines_design_gf2 (n : ℕ) (hn : 0 < n) :
    let q := 2 ^ n
    ∃ (_ : Fintype (GaloisField 2 n)) (_ : DecidableEq (GaloisField 2 n))
      (P : Equipartition (GaloisField 2 n)),
      Fintype.card (GaloisField 2 n) = q ∧
      Fintype.card (GaloisField 2 n) * #P.first = q ^ 2 / 2 ∧
      (∀ a a' b b', (a, b) ≠ (a', b') →
        ∑ p : GaloisField 2 n × GaloisField 2 n,
          pairedLinesVec P a b p * pairedLinesVec P a' b' p = 0) ∧
      IsDesign (fun i : GaloisField 2 n × P.first => pairedLinesSupport P i.1 i.2)
        (2 * q) 4 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnatCard : Nat.card (GaloisField 2 n) = 2 ^ n := GaloisField.card 2 n hn.ne'
  have hfin : Finite (GaloisField 2 n) :=
    Nat.finite_of_card_ne_zero (by rw [hnatCard]; positivity)
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, hnatCard]
  have heven : Even (Fintype.card (GaloisField 2 n)) := by
    rw [hcard]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ⟨2 ^ m, by rw [pow_succ]; ring⟩
  let P := equipartitionOfEven heven
  have h2 : 2 * #P.first = 2 ^ n := by
    rw [P.two_mul_card_first, hcard]
  have hprod' : 2 ^ n * #P.first = (2 ^ n) ^ 2 / 2 := by
    have hsq : 2 * (2 ^ n * #P.first) = (2 ^ n) ^ 2 := by nlinarith [h2]
    omega
  have hprod : Fintype.card (GaloisField 2 n) * #P.first = (2 ^ n) ^ 2 / 2 := by
    rw [hcard]
    exact hprod'
  refine ⟨inferInstance, inferInstance, P, hcard, hprod,
    fun a a' b b' hne => pairedLinesVec_orthogonal P hne, ?_⟩
  simpa [hcard] using isDesign_pairedLinesSupport P

end PairedLines

/-! ### A Unitary in Which All Rows Participate -/

section AllRows

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A half-set `Q ⊆ 𝔽_q^*` satisfying `Q ∩ (-Q) = ∅` and `Q ∪ (-Q) = 𝔽_q^*`. -/
structure OddFieldHalfSet (F : Type*) [Field F] [Fintype F] [DecidableEq F] where
  /-- The subset `Q ⊆ 𝔽_q^*`. -/
  set : Finset F
  /-- `0 ∉ Q`. -/
  zero_notMem : (0 : F) ∉ set
  /-- `Q ∩ (-Q) = ∅`. -/
  disjoint_neg : ∀ x ∈ set, -x ∉ set
  /-- Every nonzero element lies in `Q` or `-Q`. -/
  mem_or_neg_mem : ∀ x : F, x ≠ 0 → x ∈ set ∨ -x ∈ set

theorem OddFieldHalfSet.ne_zero_of_mem (Q : OddFieldHalfSet F) {x : F} (hx : x ∈ Q.set) :
    x ≠ 0 := fun h => Q.zero_notMem (h ▸ hx)

theorem OddFieldHalfSet.two_mul_card (Q : OddFieldHalfSet F) :
    2 * #Q.set = Fintype.card F - 1 := by
  let negQ : Finset F := Q.set.image Neg.neg
  have hdisj : Disjoint Q.set negQ := by
    rw [Finset.disjoint_left]
    intro x hx hneg
    rcases Finset.mem_image.mp hneg with ⟨y, hy, rfl⟩
    exact Q.disjoint_neg y hy hx
  have hcard_neg : #negQ = #Q.set :=
    Finset.card_image_of_injective _ neg_injective
  have hunion : Q.set ∪ negQ = Finset.univ.erase (0 : F) := by
    ext x
    simp only [negQ, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact Q.ne_zero_of_mem hx
      · exact neg_ne_zero.mpr (Q.ne_zero_of_mem hy)
    · intro hx
      rcases Q.mem_or_neg_mem x hx with h | h
      · exact Or.inl h
      · exact Or.inr ⟨-x, h, neg_neg x⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_neg] at hcard
  omega

theorem OddFieldHalfSet.two_ne_zero (Q : OddFieldHalfSet F) (hnonempty : Q.set.Nonempty) :
    (2 : F) ≠ 0 := by
  obtain ⟨x, hx⟩ := hnonempty
  intro h2
  have hneg : -x = x := by
    have : x + x = 0 := by
      have : (2 : F) * x = 0 := by rw [h2, zero_mul]
      rwa [two_mul] at this
    exact neg_eq_iff_add_eq_zero.mpr this
  exact Q.disjoint_neg x hx (hneg.symm ▸ hx)

omit [DecidableEq F] in
theorem odd_card_two_ne_zero (hodd : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using h2)
  have hprime : (ringChar F).Prime := by
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
    · exact hp
    · rw [h0] at hdvd
      exact absurd hdvd (by decide)
  have hrc2 : ringChar F = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hprime.ne_one
  have heven : Fintype.card F % 2 = 0 := FiniteField.even_card_iff_char_two.mp hrc2
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Every finite field of odd cardinality admits a half-set `Q ⊆ 𝔽_q^*`. -/
noncomputable def oddFieldHalfSetOfOdd (hodd : Odd (Fintype.card F)) : OddFieldHalfSet F :=
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  have h2 : (2 : F) ≠ 0 := odd_card_two_ne_zero hodd
  have hne_neg : ∀ x : F, x ≠ 0 → x ≠ -x := by
    intro x hx heq
    have : (2 : F) * x = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp heq
    exact hx ((mul_eq_zero.mp this).resolve_left h2)
  { set := Finset.univ.filter fun x => x ≠ 0 ∧ (e x).val < (e (-x)).val
    zero_notMem := by simp
    disjoint_neg := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_neg] at hx ⊢
      intro hneg
      omega
    mem_or_neg_mem := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_neg]
      have hne : (e x).val ≠ (e (-x)).val := fun h => hne_neg x hx (e.injective (Fin.ext h))
      rcases lt_trichotomy (e x).val (e (-x)).val with hlt | heq | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact (hne heq).elim
      · exact Or.inr ⟨neg_ne_zero.mpr hx, hgt⟩ }

/-- The punctured affine plane `P = (𝔽_q × 𝔽_q) \ {(0, 0)}`. -/
abbrev PuncturedPlane (F : Type*) [Zero F] := {p : F × F // p ≠ (0, 0)}

/-- Row index set for the `q^2 - 1` vectors of the punctured-plane construction:
`q(q-1)/2` Type-1 vectors, `q(q-1)/2` Type-2 vectors, and `q-1` Type-3 vectors. -/
inductive AllRowsIndex (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (Q : OddFieldHalfSet F) : Type _
  | type1 (a : F) (b : Q.set)
  | type2 (a : F) (b : Q.set)
  | type3 (c : {x : F // x ≠ 0})

/-- Equivalence expressing `AllRowsIndex F Q` as a disjoint sum of finite types. -/
def allRowsIndexEquivSum (Q : OddFieldHalfSet F) :
    AllRowsIndex F Q ≃ (F × Q.set) ⊕ (F × Q.set) ⊕ {x : F // x ≠ 0} where
  toFun
    | .type1 a b => Sum.inl (a, b)
    | .type2 a b => Sum.inr (Sum.inl (a, b))
    | .type3 c => Sum.inr (Sum.inr c)
  invFun
    | Sum.inl (a, b) => .type1 a b
    | Sum.inr (Sum.inl (a, b)) => .type2 a b
    | Sum.inr (Sum.inr c) => .type3 c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a, b⟩ | ⟨a, b⟩ | c <;> rfl

/-- Decidable equality on `AllRowsIndex F Q`, transported along `allRowsIndexEquivSum`. -/
local instance instDecidableEqAllRowsIndex (Q : OddFieldHalfSet F) :
    DecidableEq (AllRowsIndex F Q) :=
  (allRowsIndexEquivSum Q).decidableEq

/-- `Fintype` instance on `AllRowsIndex F Q`, transported along `allRowsIndexEquivSum`. -/
noncomputable local instance instFintypeAllRowsIndex (Q : OddFieldHalfSet F) :
    Fintype (AllRowsIndex F Q) :=
  Fintype.ofEquiv _ (allRowsIndexEquivSum Q).symm

theorem card_puncturedPlane :
    Fintype.card (PuncturedPlane F) = Fintype.card F ^ 2 - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_subtype_eq, sq]

theorem card_allRowsIndex (Q : OddFieldHalfSet F) :
    Fintype.card (AllRowsIndex F Q) = Fintype.card F ^ 2 - 1 := by
  rw [Fintype.card_congr (allRowsIndexEquivSum Q), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  have hQ := Q.two_mul_card
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  zify [hpos] at hQ ⊢
  have hsq : (1 : ℕ) ≤ Fintype.card F ^ 2 := by nlinarith
  zify [hsq]
  nlinarith

/-- The `q^2 - 1` vectors of the punctured-plane construction, indexed by `AllRowsIndex F Q` on
`PuncturedPlane F`. -/
def allRowsVec (Q : OddFieldHalfSet F) : AllRowsIndex F Q → PuncturedPlane F → ℤ
  | .type1 a b, p =>
      if p.val.1 = 0 ∧ p.val.2 = b.val then 1
      else if p.val.1 ∈ Q.set ∧ p.val.2 = a * p.val.1 + b.val then 1
      else if p.val.1 ∈ Q.set ∧ p.val.2 = a * p.val.1 - b.val then -1
      else 0
  | .type2 a b, p =>
      if p.val.1 = 0 ∧ p.val.2 = -b.val then 1
      else if -p.val.1 ∈ Q.set ∧ p.val.2 = a * p.val.1 - b.val then 1
      else if -p.val.1 ∈ Q.set ∧ p.val.2 = a * p.val.1 + b.val then -1
      else 0
  | .type3 c, p =>
      if p.val.1 = c.val then 1 else 0

theorem allRowsVec_entries (Q : OddFieldHalfSet F) (i : AllRowsIndex F Q) (p : PuncturedPlane F) :
    allRowsVec Q i p = 0 ∨ allRowsVec Q i p = 1 ∨ allRowsVec Q i p = -1 := by
  cases i <;> dsimp only [allRowsVec] <;> split_ifs <;> simp

/-- Support of row `i` in `PuncturedPlane F`. -/
def allRowsSupport (Q : OddFieldHalfSet F) (i : AllRowsIndex F Q) :
    Finset (PuncturedPlane F) :=
  Finset.univ.filter fun p => allRowsVec Q i p ≠ 0

private theorem mem_allRowsSupport_type1 (Q : OddFieldHalfSet F) (a : F) (b : Q.set)
    (p : PuncturedPlane F) :
    p ∈ allRowsSupport Q (.type1 a b) ↔
      (p.val.1 = 0 ∧ p.val.2 = b.val) ∨
      (p.val.1 ∈ Q.set ∧ (p.val.2 = a * p.val.1 + b.val ∨ p.val.2 = a * p.val.1 - b.val)) := by
  unfold allRowsSupport allRowsVec
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h1 h2 h3
  · exact ⟨fun _ => Or.inl h1, fun _ => by decide⟩
  · exact ⟨fun _ => Or.inr ⟨h2.1, Or.inl h2.2⟩, fun _ => by decide⟩
  · exact ⟨fun _ => Or.inr ⟨h3.1, Or.inr h3.2⟩, fun _ => by decide⟩
  · constructor
    · intro h; exact (h rfl).elim
    · rintro (h | ⟨hx, hy | hy⟩)
      · exact (h1 h).elim
      · exact (h2 ⟨hx, hy⟩).elim
      · exact (h3 ⟨hx, hy⟩).elim

/-- Negation symmetry on `PuncturedPlane F`: `(x, y) ↦ (-x, -y)` swaps Type-1 and Type-2 rows
with the same slope `a` and parameter `b`. -/
private def negPlaneEquiv : PuncturedPlane F ≃ PuncturedPlane F where
  toFun p := ⟨(-p.val.1, -p.val.2), fun h => p.property (Prod.ext
    (neg_eq_zero.mp (congrArg Prod.fst h))
    (neg_eq_zero.mp (congrArg Prod.snd h)))⟩
  invFun p := ⟨(-p.val.1, -p.val.2), fun h => p.property (Prod.ext
    (neg_eq_zero.mp (congrArg Prod.fst h))
    (neg_eq_zero.mp (congrArg Prod.snd h)))⟩
  left_inv _ := Subtype.ext (Prod.ext (neg_neg _) (neg_neg _))
  right_inv _ := Subtype.ext (Prod.ext (neg_neg _) (neg_neg _))

private theorem allRowsVec_type2_eq_type1_neg (Q : OddFieldHalfSet F) (a : F) (b : Q.set)
    (p : PuncturedPlane F) :
    allRowsVec Q (.type2 a b) p = allRowsVec Q (.type1 a b) (negPlaneEquiv p) := by
  unfold allRowsVec negPlaneEquiv
  simp only [Equiv.coe_fn_mk, neg_eq_zero, mul_neg]
  have h1 : p.val.2 = -b.val ↔ -p.val.2 = b.val := by
    constructor <;> intro h <;> linear_combination -h
  have h2 : p.val.2 = a * p.val.1 - b.val ↔ -p.val.2 = -(a * p.val.1) + b.val := by
    constructor <;> intro h <;> linear_combination -h
  have h3 : p.val.2 = a * p.val.1 + b.val ↔ -p.val.2 = -(a * p.val.1) - b.val := by
    constructor <;> intro h <;> linear_combination -h
  simp only [h1, h2, h3]

/-- The Type-2 support is the image of the Type-1 support under `negPlaneEquiv`. -/
private theorem allRowsSupport_type2 (Q : OddFieldHalfSet F) (a : F) (b : Q.set) :
    allRowsSupport Q (.type2 a b) =
      (allRowsSupport Q (.type1 a b)).map negPlaneEquiv.symm.toEmbedding := by
  ext p
  simp [allRowsSupport, allRowsVec_type2_eq_type1_neg]

private theorem mem_allRowsSupport_type2 (Q : OddFieldHalfSet F) (a : F) (b : Q.set)
    (p : PuncturedPlane F) :
    p ∈ allRowsSupport Q (.type2 a b) ↔
      (p.val.1 = 0 ∧ p.val.2 = -b.val) ∨
      (-p.val.1 ∈ Q.set ∧ (p.val.2 = a * p.val.1 - b.val ∨ p.val.2 = a * p.val.1 + b.val)) := by
  rw [allRowsSupport_type2, Finset.mem_map_equiv, Equiv.symm_symm, mem_allRowsSupport_type1]
  simp only [negPlaneEquiv, Equiv.coe_fn_mk, neg_eq_zero, mul_neg]
  have h1 : -p.val.2 = b.val ↔ p.val.2 = -b.val := by
    constructor <;> intro h <;> linear_combination -h
  have h2 : -p.val.2 = -(a * p.val.1) + b.val ↔ p.val.2 = a * p.val.1 - b.val := by
    constructor <;> intro h <;> linear_combination -h
  have h3 : -p.val.2 = -(a * p.val.1) - b.val ↔ p.val.2 = a * p.val.1 + b.val := by
    constructor <;> intro h <;> linear_combination -h
  simp only [h1, h2, h3]

private theorem allRowsVec_inter_and_orth_of_disjoint (Q : OddFieldHalfSet F)
    {i j : AllRowsIndex F Q}
    (hdisj : ∀ p : PuncturedPlane F, ¬(p ∈ allRowsSupport Q i ∧ p ∈ allRowsSupport Q j)) :
    #(allRowsSupport Q i ∩ allRowsSupport Q j) ≤ 2 ∧
      ∑ p : PuncturedPlane F, allRowsVec Q i p * allRowsVec Q j p = 0 := by
  refine ⟨?_, ?_⟩
  · have hempty : allRowsSupport Q i ∩ allRowsSupport Q j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      exact fun p hp => hdisj p (Finset.mem_inter.mp hp)
    simp [hempty]
  · refine Finset.sum_eq_zero fun p _ => ?_
    by_cases h1 : allRowsVec Q i p = 0
    · simp [h1]
    · by_cases h2 : allRowsVec Q j p = 0
      · simp [h2]
      · exact (hdisj p ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩).elim

private theorem allRowsVec_inter_and_orth_of_subset_pair (Q : OddFieldHalfSet F)
    {i j : AllRowsIndex F Q} {p0 p1 : PuncturedPlane F} (hp : p0 ≠ p1)
    (hinter : ∀ p : PuncturedPlane F,
      p ∈ allRowsSupport Q i ∧ p ∈ allRowsSupport Q j → p = p0 ∨ p = p1)
    (hsum : allRowsVec Q i p0 * allRowsVec Q j p0 + allRowsVec Q i p1 * allRowsVec Q j p1 = 0) :
    #(allRowsSupport Q i ∩ allRowsSupport Q j) ≤ 2 ∧
      ∑ p : PuncturedPlane F, allRowsVec Q i p * allRowsVec Q j p = 0 := by
  have hsub : allRowsSupport Q i ∩ allRowsSupport Q j ⊆ {p0, p1} := by
    intro p hmem
    simpa [Finset.mem_insert, Finset.mem_singleton] using hinter p (Finset.mem_inter.mp hmem)
  refine ⟨(Finset.card_le_card hsub).trans Finset.card_le_two, ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ ({p0, p1} : Finset (PuncturedPlane F)))
    (fun p _ hnot => by
      by_cases h1 : allRowsVec Q i p = 0
      · simp [h1]
      · by_cases h2 : allRowsVec Q j p = 0
        · simp [h2]
        · exfalso
          have := hinter p ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rcases this with rfl | rfl <;> tauto)]
  rw [Finset.sum_pair hp]
  exact hsum

/-- At a common support point of two rows, the product of their values is `±1`. -/
private theorem allRowsVec_mul_eq_one_or (Q : OddFieldHalfSet F) {i j : AllRowsIndex F Q}
    {p : PuncturedPlane F} (hi : p ∈ allRowsSupport Q i) (hj : p ∈ allRowsSupport Q j) :
    allRowsVec Q i p * allRowsVec Q j p = 1 ∨ allRowsVec Q i p * allRowsVec Q j p = -1 := by
  simp only [allRowsSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  rcases allRowsVec_entries Q i p with h | h | h <;>
    rcases allRowsVec_entries Q j p with h' | h' | h' <;> simp_all

/-- The intersection bound and orthogonality transfer along a relabelling `e` of the plane. -/
private theorem allRowsVec_inter_and_orth_of_comp (Q : OddFieldHalfSet F)
    (e : PuncturedPlane F ≃ PuncturedPlane F) {i j i' j' : AllRowsIndex F Q}
    (hi : ∀ p, allRowsVec Q i p = allRowsVec Q i' (e p))
    (hj : ∀ p, allRowsVec Q j p = allRowsVec Q j' (e p))
    (h : #(allRowsSupport Q i' ∩ allRowsSupport Q j') ≤ 2 ∧
      ∑ p : PuncturedPlane F, allRowsVec Q i' p * allRowsVec Q j' p = 0) :
    #(allRowsSupport Q i ∩ allRowsSupport Q j) ≤ 2 ∧
      ∑ p : PuncturedPlane F, allRowsVec Q i p * allRowsVec Q j p = 0 := by
  have hS : allRowsSupport Q i ∩ allRowsSupport Q j =
      (allRowsSupport Q i' ∩ allRowsSupport Q j').map e.symm.toEmbedding := by
    ext p
    simp [allRowsSupport, hi, hj]
  refine ⟨by rw [hS, Finset.card_map]; exact h.1, ?_⟩
  simp_rw [hi, hj]
  exact (Equiv.sum_comp e fun p => allRowsVec Q i' p * allRowsVec Q j' p).trans h.2

private theorem mem_allRowsSupport_type3 (Q : OddFieldHalfSet F) (c : {x : F // x ≠ 0})
    (p : PuncturedPlane F) :
    p ∈ allRowsSupport Q (.type3 c) ↔ p.val.1 = c.val := by
  unfold allRowsSupport allRowsVec
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h <;> simp [h]

private theorem add_ne_sub_of_mem_halfSet (Q : OddFieldHalfSet F) (hodd : Odd (Fintype.card F))
    {b : F} (hb : b ∈ Q.set) (t : F) : t + b ≠ t - b := by
  intro h
  have h2b : (2 : F) * b = 0 := by
    have : b = -b := by linear_combination h
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp this
  exact Q.ne_zero_of_mem hb ((mul_eq_zero.mp h2b).resolve_left (odd_card_two_ne_zero hodd))

/-- Every row in the punctured-plane construction has support cardinality `q = |𝔽_q|`. -/
theorem card_allRowsSupport (Q : OddFieldHalfSet F) (hodd : Odd (Fintype.card F))
    (i : AllRowsIndex F Q) :
    #(allRowsSupport Q i) = Fintype.card F := by
  have h2Q := Q.two_mul_card
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have htype1 : ∀ (a : F) (b : Q.set), #(allRowsSupport Q (.type1 a b)) = Fintype.card F := by
    intro a b
    let p0 : PuncturedPlane F :=
      ⟨(0, b.val), fun h => Q.ne_zero_of_mem b.property (congrArg Prod.snd h)⟩
    let S₁ : Finset (PuncturedPlane F) :=
      Q.set.attach.image fun x =>
        ⟨(x.val, a * x.val + b.val), fun h => Q.ne_zero_of_mem x.property (congrArg Prod.fst h)⟩
    let S₂ : Finset (PuncturedPlane F) :=
      Q.set.attach.image fun x =>
        ⟨(x.val, a * x.val - b.val), fun h => Q.ne_zero_of_mem x.property (congrArg Prod.fst h)⟩
    have hEq : allRowsSupport Q (.type1 a b) = insert p0 (S₁ ∪ S₂) := by
      ext p
      rw [mem_allRowsSupport_type1, Finset.mem_insert, Finset.mem_union]
      simp only [S₁, S₂, Finset.mem_image, Finset.mem_attach, true_and, Subtype.ext_iff,
        Prod.ext_iff, p0]
      constructor
      · rintro (⟨hx, hy⟩ | ⟨hx, hy | hy⟩)
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr (Or.inl ⟨⟨p.val.1, hx⟩, rfl, hy.symm⟩)
        · exact Or.inr (Or.inr ⟨⟨p.val.1, hx⟩, rfl, hy.symm⟩)
      · rintro (⟨hx, hy⟩ | ⟨⟨x, hx⟩, rfl, hy⟩ | ⟨⟨x, hx⟩, rfl, hy⟩)
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨hx, Or.inl hy.symm⟩
        · exact Or.inr ⟨hx, Or.inr hy.symm⟩
    have hp0 : p0 ∉ S₁ ∪ S₂ := by
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.ext_iff, Prod.ext_iff, p0]
      rintro (⟨⟨x, hx⟩, hx0, _⟩ | ⟨⟨x, hx⟩, hx0, _⟩) <;> exact Q.ne_zero_of_mem hx hx0
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S₁, S₂, Finset.mem_image, Finset.mem_attach, true_and, Subtype.ext_iff,
        Prod.ext_iff] at hp1 hp2
      rcases hp1 with ⟨⟨x₁, _⟩, hx1, hy1⟩
      rcases hp2 with ⟨⟨x₂, _⟩, hx2, hy2⟩
      have hx : x₁ = x₂ := hx1.trans hx2.symm
      subst hx
      exact add_ne_sub_of_mem_halfSet Q hodd b.property (a * x₁) (hy1.trans hy2.symm)
    have hcard1 : #S₁ = #Q.set := by
      rw [Finset.card_image_of_injective _ (fun x₁ x₂ h =>
        Subtype.ext (congrArg (fun p : PuncturedPlane F => p.val.1) h)), Finset.card_attach]
    have hcard2 : #S₂ = #Q.set := by
      rw [Finset.card_image_of_injective _ (fun x₁ x₂ h =>
        Subtype.ext (congrArg (fun p : PuncturedPlane F => p.val.1) h)), Finset.card_attach]
    rw [hEq, Finset.card_insert_of_notMem hp0, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
    omega
  cases i with
  | type1 a b => exact htype1 a b
  | type2 a b => rw [allRowsSupport_type2, Finset.card_map, htype1]
  | type3 c =>
    let S : Finset (PuncturedPlane F) :=
      Finset.univ.image fun y : F => ⟨(c.val, y), fun h => c.property (congrArg Prod.fst h)⟩
    have hEq : allRowsSupport Q (.type3 c) = S := by
      ext p
      rw [mem_allRowsSupport_type3]
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Subtype.ext_iff, Prod.ext_iff]
      exact ⟨fun h => ⟨p.val.2, h.symm, rfl⟩, fun ⟨_, hx, _⟩ => hx.symm⟩
    rw [hEq, Finset.card_image_of_injective _ (fun y₁ y₂ h =>
      congrArg (fun p : PuncturedPlane F => p.val.2) h), Finset.card_univ]

/-- Every `z ≠ 0` has a unique sign `s = ±1` with `s z ∈ Q`. -/
private theorem exists_sign_mul_mem (Q : OddFieldHalfSet F) {z : F} (hz : z ≠ 0) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (s : F) * z ∈ Q.set ∧
      ∀ s' : ℤ, (s' = 1 ∨ s' = -1) → (s' : F) * z ∈ Q.set → s' = s := by
  obtain ⟨s, hs, hmem⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (s : F) * z ∈ Q.set := by
    rcases Q.mem_or_neg_mem z hz with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  refine ⟨s, hs, hmem, fun s' hs' hmem' => ?_⟩
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at hmem hmem' ⊢
  exacts [absurd hmem' (Q.disjoint_neg z hmem), absurd hmem (Q.disjoint_neg z hmem')]

/-- Off the axis `x = 0`, the Type-1 row `(a, b)` takes the value `s = ±1` at `(x, a x + s b)`. -/
private theorem allRowsVec_type1_of_mem (Q : OddFieldHalfSet F) (hodd : Odd (Fintype.card F))
    {a : F} {b : Q.set} {s : ℤ} (hs : s = 1 ∨ s = -1) {p : PuncturedPlane F}
    (hx : p.val.1 ∈ Q.set) (hy : p.val.2 = a * p.val.1 + s * b.val) :
    allRowsVec Q (.type1 a b) p = s := by
  have hne := add_ne_sub_of_mem_halfSet Q hodd b.property (a * p.val.1)
  rcases hs with rfl | rfl <;> push_cast at hy <;>
    simp [allRowsVec, Q.ne_zero_of_mem hx, hx, hy, ← sub_eq_add_neg, hne.symm]

/-- On the axis `x = 0`, the Type-1 row `(a, b)` is supported only at `(0, b)`, with value `1`. -/
private theorem allRowsSupport_type1_axis (Q : OddFieldHalfSet F) {a : F} {b : Q.set}
    {p : PuncturedPlane F} (hp : p ∈ allRowsSupport Q (.type1 a b)) (hx : p.val.1 = 0) :
    p.val.2 = b.val ∧ allRowsVec Q (.type1 a b) p = 1 := by
  rw [mem_allRowsSupport_type1] at hp
  have hy : p.val.2 = b.val := hp.elim And.right fun h => absurd (hx ▸ h.1) Q.zero_notMem
  exact ⟨hy, by simp [allRowsVec, hx, hy]⟩

/-- Off the axis `x = 0`, a point of the Type-1 row `(a, b)` lies over `Q` at height `a x + s b`,
where `s = ±1` is the row's value there. -/
private theorem allRowsSupport_type1_offAxis (Q : OddFieldHalfSet F) (hodd : Odd (Fintype.card F))
    {a : F} {b : Q.set} {p : PuncturedPlane F} (hp : p ∈ allRowsSupport Q (.type1 a b))
    (hx : p.val.1 ≠ 0) :
    p.val.1 ∈ Q.set ∧ (allRowsVec Q (.type1 a b) p = 1 ∨ allRowsVec Q (.type1 a b) p = -1) ∧
      p.val.2 = a * p.val.1 + allRowsVec Q (.type1 a b) p * b.val := by
  rw [mem_allRowsSupport_type1] at hp
  obtain ⟨hQ, hy⟩ := hp.resolve_left fun h => hx h.1
  obtain ⟨s, hs, hys⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ p.val.2 = a * p.val.1 + s * b.val := by
    rcases hy with hy | hy
    exacts [⟨1, Or.inl rfl, by push_cast; linear_combination hy⟩,
      ⟨-1, Or.inr rfl, by push_cast; linear_combination hy⟩]
  rw [allRowsVec_type1_of_mem Q hodd hs hQ hys]
  exact ⟨hQ, hs, hys⟩

/-- Off the axis, a common point `(x, y)` of the Type-1 rows `(a, b)` and `(a', b')`, with values
`s` and `s'` there, satisfies `(a - a') x = s (s s' b' - b)`. -/
private theorem type1_type1_offAxis_eq (Q : OddFieldHalfSet F) (hodd : Odd (Fintype.card F))
    {a a' : F} {b b' : Q.set} {p : PuncturedPlane F} (hp : p ∈ allRowsSupport Q (.type1 a b))
    (hp' : p ∈ allRowsSupport Q (.type1 a' b')) (hx : p.val.1 ≠ 0) :
    p.val.1 ∈ Q.set ∧ (allRowsVec Q (.type1 a b) p = 1 ∨ allRowsVec Q (.type1 a b) p = -1) ∧
      p.val.2 = a * p.val.1 + allRowsVec Q (.type1 a b) p * b.val ∧
      (a - a') * p.val.1 = allRowsVec Q (.type1 a b) p *
        ((allRowsVec Q (.type1 a b) p * allRowsVec Q (.type1 a' b') p : ℤ) * b'.val - b.val) := by
  obtain ⟨hQ, hs, hy⟩ := allRowsSupport_type1_offAxis Q hodd hp hx
  obtain ⟨-, -, hy'⟩ := allRowsSupport_type1_offAxis Q hodd hp' hx
  refine ⟨hQ, hs, hy, ?_⟩
  set s := allRowsVec Q (.type1 a b) p
  set s' := allRowsVec Q (.type1 a' b') p
  have hss : (s : F) * s = 1 := by rcases hs with h | h <;> simp [h]
  push_cast
  linear_combination hy' - hy - ((s' : F) * b'.val) * hss

/-- Two Type-1 rows with slopes `a ≠ a'` have exactly one common point with value product
`c = ±1` when `c b' ≠ b`: the point over `±(c b' - b) / (a - a')` whose first coordinate is in
`Q`. -/
private theorem type1_type1_class (Q : OddFieldHalfSet F) (hodd : Odd (Fintype.card F))
    {a a' : F} (ha : a ≠ a') (b b' : Q.set) {c : ℤ} (hc : c = 1 ∨ c = -1)
    (hz : (c : F) * b'.val - b.val ≠ 0) :
    ∃ P : PuncturedPlane F,
      allRowsVec Q (.type1 a b) P * allRowsVec Q (.type1 a' b') P = c ∧
      ∀ p ∈ allRowsSupport Q (.type1 a b), p ∈ allRowsSupport Q (.type1 a' b') →
        allRowsVec Q (.type1 a b) p * allRowsVec Q (.type1 a' b') p = c → p = P := by
  have ha' : a - a' ≠ 0 := sub_ne_zero.mpr ha
  obtain ⟨s, hs, hsx, hsuniq⟩ := exists_sign_mul_mem Q (div_ne_zero hz ha')
  set x := ((c : F) * b'.val - b.val) / (a - a') with hxdef
  have hsc : s * c = 1 ∨ s * c = -1 := by
    rcases hs with rfl | rfl <;> rcases hc with rfl | rfl <;> simp
  refine ⟨⟨(s * x, a * (s * x) + s * b.val), fun h => Q.ne_zero_of_mem hsx (congrArg Prod.fst h)⟩,
    ?_, fun p hp hp' hpc => ?_⟩
  · rw [allRowsVec_type1_of_mem Q hodd hs hsx rfl, allRowsVec_type1_of_mem Q hodd hsc hsx ?_]
    · rcases hs with rfl | rfl <;> ring
    · dsimp only
      rw [hxdef]
      field_simp
      push_cast
      ring
  by_cases hx0 : p.val.1 = 0
  · -- On the axis both values are `1`, so `c = 1` and `b = b'`, contradicting `c b' ≠ b`.
    obtain ⟨hy, hv⟩ := allRowsSupport_type1_axis Q hp hx0
    obtain ⟨hy', hv'⟩ := allRowsSupport_type1_axis Q hp' hx0
    rw [hv, hv', one_mul] at hpc
    subst hpc
    exact absurd (by rw [← hy, ← hy']; push_cast; ring) hz
  obtain ⟨hQ, hsp, hy, heq⟩ := type1_type1_offAxis_eq Q hodd hp hp' hx0
  rw [hpc] at heq
  have hpx : p.val.1 = allRowsVec Q (.type1 a b) p * x := by
    rw [hxdef, mul_div_assoc', eq_div_iff ha']
    linear_combination heq
  have hss := hsuniq _ hsp (by rwa [hpx] at hQ)
  rw [hss] at hpx hy
  exact Subtype.ext (Prod.ext hpx (by rw [hy, hpx]))

/-- Helper for Type 1 vs Type 1 (same half-set `Q`), capturing both intersection bound `≤ 2`
and orthogonality simultaneously. -/
private theorem type1_type1_inter_and_orth (Q : OddFieldHalfSet F) (hodd : Odd (Fintype.card F))
    {a a' : F} {b b' : Q.set} (hne : (a, b) ≠ (a', b')) :
    #(allRowsSupport Q (.type1 a b) ∩ allRowsSupport Q (.type1 a' b')) ≤ 2 ∧
      ∑ p : PuncturedPlane F,
        allRowsVec Q (.type1 a b) p * allRowsVec Q (.type1 a' b') p = 0 := by
  have hdisj_sum : ∀ {x y : F}, x ∈ Q.set → y ∈ Q.set → x + y ≠ 0 := by
    intro x y hx hy hxy
    have : y = -x := eq_neg_of_add_eq_zero_right hxy
    exact Q.disjoint_neg x hx (this ▸ hy)
  by_cases ha : a = a'
  · subst ha
    have hb : b ≠ b' := fun h => hne (by rw [h])
    have hdisj : ∀ p : PuncturedPlane F,
        ¬(p ∈ allRowsSupport Q (.type1 a b) ∧ p ∈ allRowsSupport Q (.type1 a b')) := by
      intro p ⟨h1, h2'⟩
      rw [mem_allRowsSupport_type1] at h1 h2'
      rcases h1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1 | hy1⟩ <;> rcases h2' with ⟨hx2, hy2⟩ | ⟨hx2, hy2 | hy2⟩
      · exact hb (Subtype.ext (hy1.symm.trans hy2))
      · exact Q.ne_zero_of_mem hx2 hx1
      · exact Q.ne_zero_of_mem hx2 hx1
      · exact Q.ne_zero_of_mem hx1 hx2
      · exact hb (Subtype.ext (add_left_cancel (hy1.symm.trans hy2)))
      · exact hdisj_sum b.property b'.property (by linear_combination hy1.symm.trans hy2)
      · exact Q.ne_zero_of_mem hx1 hx2
      · exact hdisj_sum b.property b'.property (by linear_combination -(hy1.symm.trans hy2))
      · exact hb (Subtype.ext (by linear_combination -(hy1.symm.trans hy2)))
    exact allRowsVec_inter_and_orth_of_disjoint Q hdisj
  -- `a ≠ a'`: one common point with product `-1`, and one with product `+1`.
  obtain ⟨Pneg, hvNeg, hPneg⟩ := type1_type1_class Q hodd ha b b' (Or.inr rfl) (by
    push_cast
    exact fun h => hdisj_sum b'.property b.property (by linear_combination -h))
  -- The `+1` point is the axis point `(0, b)` if `b = b'`, and off the axis otherwise.
  obtain ⟨Ppos, hvPos, hPpos⟩ : ∃ P : PuncturedPlane F,
      allRowsVec Q (.type1 a b) P * allRowsVec Q (.type1 a' b') P = 1 ∧
      ∀ p ∈ allRowsSupport Q (.type1 a b), p ∈ allRowsSupport Q (.type1 a' b') →
        allRowsVec Q (.type1 a b) p * allRowsVec Q (.type1 a' b') p = 1 → p = P := by
    by_cases hb : b = b'
    · subst hb
      refine ⟨⟨(0, b.val), fun h => Q.ne_zero_of_mem b.property (congrArg Prod.snd h)⟩,
        by simp [allRowsVec], fun p hp hp' hpc => ?_⟩
      by_cases hx : p.val.1 = 0
      · exact Subtype.ext (Prod.ext hx (allRowsSupport_type1_axis Q hp hx).1)
      obtain ⟨-, -, -, heq⟩ := type1_type1_offAxis_eq Q hodd hp hp' hx
      simp only [hpc, Int.cast_one, one_mul, sub_self, mul_zero, mul_eq_zero, sub_eq_zero] at heq
      exact (heq.elim ha hx).elim
    · exact type1_type1_class Q hodd ha b b' (Or.inl rfl) (by
        rw [Int.cast_one, one_mul, sub_ne_zero]
        exact fun h => hb (Subtype.ext h.symm))
  refine allRowsVec_inter_and_orth_of_subset_pair Q (p0 := Ppos) (p1 := Pneg)
    (fun h => by simp [h, hvNeg] at hvPos)
    (fun p ⟨hp, hp'⟩ => ?_) (by rw [hvPos, hvNeg]; norm_num)
  rcases allRowsVec_mul_eq_one_or Q hp hp' with h | h
  exacts [Or.inl (hPpos p hp hp' h), Or.inr (hPneg p hp hp' h)]

/-- Helper for Type 1 vs Type 3, capturing both intersection bound `≤ 2` and orthogonality. -/
private theorem type1_type3_inter_and_orth (Q : OddFieldHalfSet F) (hodd : Odd (Fintype.card F))
    (a : F) (b : Q.set) (c : {x : F // x ≠ 0}) :
    #(allRowsSupport Q (.type1 a b) ∩ allRowsSupport Q (.type3 c)) ≤ 2 ∧
      ∑ p : PuncturedPlane F,
        allRowsVec Q (.type1 a b) p * allRowsVec Q (.type3 c) p = 0 := by
  by_cases hc : c.val ∈ Q.set
  · let p1 : PuncturedPlane F :=
      ⟨(c.val, a * c.val + b.val), fun h => c.property (congrArg Prod.fst h)⟩
    let p2 : PuncturedPlane F :=
      ⟨(c.val, a * c.val - b.val), fun h => c.property (congrArg Prod.fst h)⟩
    have hne := add_ne_sub_of_mem_halfSet Q hodd b.property (a * c.val)
    refine allRowsVec_inter_and_orth_of_subset_pair Q (p0 := p1) (p1 := p2)
      (fun h => hne (congrArg (fun p : PuncturedPlane F => p.val.2) h)) (fun p ⟨h1, h3⟩ => ?_)
      (by simp [allRowsVec, p1, p2, c.property, hc, hne.symm])
    rw [mem_allRowsSupport_type1] at h1
    rw [mem_allRowsSupport_type3] at h3
    rcases h1 with ⟨hx0, _⟩ | ⟨_, hy | hy⟩
    · exact (c.property (h3.symm.trans hx0)).elim
    · exact Or.inl (Subtype.ext (Prod.ext h3 (by rw [hy, h3])))
    · exact Or.inr (Subtype.ext (Prod.ext h3 (by rw [hy, h3])))
  · refine allRowsVec_inter_and_orth_of_disjoint Q fun p ⟨h1, h3⟩ => ?_
    rw [mem_allRowsSupport_type1] at h1
    rw [mem_allRowsSupport_type3] at h3
    rcases h1 with ⟨hx0, _⟩ | ⟨hxQ, _⟩
    · exact c.property (h3.symm.trans hx0)
    · exact hc (h3 ▸ hxQ)

/-- the `q^2 - 1` vectors on the punctured plane
(2), (3), and (4) are pairwise orthogonal and their supports have pairwise intersections of
cardinality at most `2`. -/
theorem allRowsVec_inter_and_orthogonal (Q : OddFieldHalfSet F) (hodd : Odd (Fintype.card F))
    {i j : AllRowsIndex F Q} (hij : i ≠ j) :
    #(allRowsSupport Q i ∩ allRowsSupport Q j) ≤ 2 ∧
      ∑ p : PuncturedPlane F, allRowsVec Q i p * allRowsVec Q j p = 0 := by
  have hsymm : ∀ {i j : AllRowsIndex F Q},
      (#(allRowsSupport Q i ∩ allRowsSupport Q j) ≤ 2 ∧
        ∑ p : PuncturedPlane F, allRowsVec Q i p * allRowsVec Q j p = 0) →
      (#(allRowsSupport Q j ∩ allRowsSupport Q i) ≤ 2 ∧
        ∑ p : PuncturedPlane F, allRowsVec Q j p * allRowsVec Q i p = 0) := by
    intro i j ⟨h1, h2⟩
    refine ⟨by rwa [Finset.inter_comm], ?_⟩
    simpa only [mul_comm] using h2
  have htype12 : ∀ (a a' : F) (b b' : Q.set),
      #(allRowsSupport Q (.type1 a b) ∩ allRowsSupport Q (.type2 a' b')) ≤ 2 ∧
        ∑ p : PuncturedPlane F,
          allRowsVec Q (.type1 a b) p * allRowsVec Q (.type2 a' b') p = 0 := by
    intro a a' b b'
    have hdisj : ∀ p : PuncturedPlane F,
        ¬(p ∈ allRowsSupport Q (.type1 a b) ∧ p ∈ allRowsSupport Q (.type2 a' b')) := by
      intro p ⟨h1, h2⟩
      rw [mem_allRowsSupport_type1] at h1
      rw [mem_allRowsSupport_type2] at h2
      rcases h1 with ⟨hx1, hy1⟩ | ⟨hx1, _⟩ <;> rcases h2 with ⟨hx2, hy2⟩ | ⟨hx2, _⟩
      · exact Q.disjoint_neg b'.val b'.property ((hy1.symm.trans hy2) ▸ b.property)
      · exact Q.ne_zero_of_mem hx2 (by simp [hx1])
      · exact Q.ne_zero_of_mem hx1 hx2
      · exact Q.disjoint_neg p.val.1 hx1 hx2
    exact allRowsVec_inter_and_orth_of_disjoint Q hdisj
  -- Type-2 rows are Type-1 rows composed with `negPlaneEquiv`, and Type-3 rows are permuted by it.
  have htype2_type3 :
      ∀ (a : F) (b : {x : F // x ∈ Q.set}) (c : {x : F // x ≠ 0}),
        #(allRowsSupport Q (.type2 a b) ∩ allRowsSupport Q (.type3 c)) ≤ 2 ∧
          ∑ p : PuncturedPlane F,
            allRowsVec Q (.type2 a b) p * allRowsVec Q (.type3 c) p = 0 := by
    intro a b c
    refine allRowsVec_inter_and_orth_of_comp Q negPlaneEquiv
      (allRowsVec_type2_eq_type1_neg Q a b) (fun p => ?_)
      (type1_type3_inter_and_orth Q hodd a b ⟨-c.val, neg_ne_zero.mpr c.property⟩)
    exact if_congr neg_inj.symm rfl rfl
  cases i with
  | type1 a b =>
    cases j with
    | type1 a' b' =>
      exact type1_type1_inter_and_orth Q hodd fun h =>
        hij (by cases h; rfl)
    | type2 a' b' =>
      exact htype12 a a' b b'
    | type3 c =>
      exact type1_type3_inter_and_orth Q hodd a b c
  | type2 a b =>
    cases j with
    | type1 a' b' =>
      exact hsymm (htype12 a' a b' b)
    | type2 a' b' =>
      exact allRowsVec_inter_and_orth_of_comp Q negPlaneEquiv
        (allRowsVec_type2_eq_type1_neg Q a b) (allRowsVec_type2_eq_type1_neg Q a' b')
        (type1_type1_inter_and_orth Q hodd fun h => hij (by cases h; rfl))
    | type3 c =>
      exact htype2_type3 a b c
  | type3 c =>
    cases j with
    | type1 a' b' =>
      exact hsymm (type1_type3_inter_and_orth Q hodd a' b' c)
    | type2 a' b' =>
      exact hsymm (htype2_type3 a' b' c)
    | type3 c' =>
      have hcc' : c.val ≠ c'.val := fun h => hij (by rw [Subtype.ext h])
      have hempty : allRowsSupport Q (.type3 c) ∩ allRowsSupport Q (.type3 c') = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rw [Finset.mem_inter, mem_allRowsSupport_type3, mem_allRowsSupport_type3] at hp
        exact hcc' (hp.1.symm.trans hp.2)
      refine ⟨by simp [hempty], Finset.sum_eq_zero fun p _ => ?_⟩
      dsimp only [allRowsVec]
      split_ifs with h1 h2
      · exact (hcc' (h1.symm.trans h2)).elim
      · ring
      · ring
      · ring

/-- orthogonality corollary. -/
theorem allRowsVec_orthogonal (Q : OddFieldHalfSet F) (hodd : Odd (Fintype.card F))
    {i j : AllRowsIndex F Q} (hij : i ≠ j) :
    ∑ p : PuncturedPlane F, allRowsVec Q i p * allRowsVec Q j p = 0 :=
  (allRowsVec_inter_and_orthogonal Q hodd hij).2

/-- The punctured-plane supports form a foundational `(q, 2)`-design (`Cslib.IsDesign`). -/
theorem isDesign_allRowsSupport (Q : OddFieldHalfSet F) (hodd : Odd (Fintype.card F)) :
    IsDesign (allRowsSupport Q) (Fintype.card F) 2 :=
  ⟨fun _ => card_allRowsSupport Q hodd _, fun _ _ hij =>
    (allRowsVec_inter_and_orthogonal Q hodd hij).1⟩

/-- The square `(q^2 - 1) × (q^2 - 1)` sign-orthogonal matrix from the punctured-plane
construction in which all rows
participate. -/
noncomputable def allRowsMatrix (Q : OddFieldHalfSet F) :
    Matrix (Fin (Fintype.card F ^ 2 - 1)) (Fin (Fintype.card F ^ 2 - 1)) ℤ :=
  letI := instFintypeAllRowsIndex Q
  let eU : PuncturedPlane F ≃ Fin (Fintype.card F ^ 2 - 1) :=
    Fintype.equivFinOfCardEq card_puncturedPlane
  let eI : AllRowsIndex F Q ≃ Fin (Fintype.card F ^ 2 - 1) :=
    Fintype.equivFinOfCardEq (card_allRowsIndex Q)
  Matrix.of fun i j => allRowsVec Q (eI.symm i) (eU.symm j)

/-- `allRowsMatrix Q` is a sign-orthogonal matrix (and hence `normalizedRowMatrix` gives a
`(q^2 - 1) × (q^2 - 1)` unitary matrix whose every row has support size `q` and pairwise
intersection at most `2`). -/
theorem allRowsMatrix_isSignOrthogonal (Q : OddFieldHalfSet F) (hodd : Odd (Fintype.card F)) :
    IsSignOrthogonalMatrix (allRowsMatrix Q) := by
  let eU : PuncturedPlane F ≃ Fin (Fintype.card F ^ 2 - 1) :=
    Fintype.equivFinOfCardEq card_puncturedPlane
  let eI : AllRowsIndex F Q ≃ Fin (Fintype.card F ^ 2 - 1) :=
    Fintype.equivFinOfCardEq (card_allRowsIndex Q)
  refine ⟨fun i j => allRowsVec_entries Q _ _, fun i => ?_, fun i j hij => ?_⟩
  · have hpos : 0 < #(allRowsSupport Q (eI.symm i)) := by
      rw [card_allRowsSupport Q hodd]
      exact Fintype.card_pos
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    refine ⟨eU p, ?_⟩
    rw [mem_rowSupport]
    simpa [allRowsMatrix, eU, eI, allRowsSupport] using hp
  · have hsum :
        ∑ k : Fin (Fintype.card F ^ 2 - 1),
          allRowsMatrix Q i k * allRowsMatrix Q j k =
        ∑ p : PuncturedPlane F,
          allRowsVec Q (eI.symm i) p * allRowsVec Q (eI.symm j) p := by
      simpa [allRowsMatrix, eU, eI] using
        (Equiv.sum_comp eU.symm (fun p => allRowsVec Q (eI.symm i) p * allRowsVec Q (eI.symm j) p))
    rw [hsum]
    exact allRowsVec_orthogonal Q hodd fun h => hij (eI.symm.injective h)

/-- The `(q^2 - 1) × (q^2 - 1)` unitary matrix of the punctured-plane construction in which
all rows participate. -/
noncomputable def allRowsUnitary (Q : OddFieldHalfSet F) (hodd : Odd (Fintype.card F)) :
    Matrix.unitaryGroup (Fin (Fintype.card F ^ 2 - 1)) ℂ :=
  normalizedRowMatrix (allRowsMatrix Q) (allRowsMatrix_isSignOrthogonal Q hodd)

end AllRows

end Cslib
