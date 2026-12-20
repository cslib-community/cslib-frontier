/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.DesignMatrixRank

import CslibFrontier.Tactic.LinarithCast

/-!
# Non-vacuity tests for matrix scaling and design matrix rank bounds

Constructs the 3-partite cyclic-group addition-table incidence matrix `addTableMatrix N` of size
`N² × (3 * N)` over `ZMod N` (row `(a, b)` has 1s in columns `(0, a)`, `(1, b)`, `(2, a + b)`),
proves both `HasPropertyS (addTableMatrix N)` and `IsDesignMatrix (addTableMatrix N) 3 N t` for
every `1 ≤ t`, and instantiates `N = 20` (`400 × 60`) to verify joint satisfiability and positivity
of `exists_l2_scaling_of_propertyS`, Theorem 1.3 (`54 ≤ rank`), Corollary 1.4 (`42 ≤ rank`), and
Lemma 2.10 (`6 ≤ rank`).
-/

@[expose] public section

namespace Cslib.LinearAlgebra.Tests

open Finset Matrix Cslib.LinearAlgebra.MatrixScaling Cslib.LinearAlgebra.DesignMatrixRank
open scoped BigOperators

/-- Column coordinate of row `(a, b)` in part `c : Fin 3` (`a`, `b`, or `a + b` in `ZMod N`). -/
def addCoord (N : ℕ) (p : ZMod N × ZMod N) : Fin 3 → ZMod N
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2
  | ⟨2, _⟩ => p.1 + p.2

/-- 3-partite addition-table incidence matrix of size `N² × (3 * N)` over `ℝ`. -/
def addTableMatrix (N : ℕ) : Matrix (ZMod N × ZMod N) (Fin 3 × ZMod N) ℝ :=
  Matrix.of fun p j => if j.2 = addCoord N p j.1 then 1 else 0

private lemma addTableMatrix_ne_zero_iff (N : ℕ) (p : ZMod N × ZMod N) (j : Fin 3 × ZMod N) :
    addTableMatrix N p j ≠ 0 ↔ j.2 = addCoord N p j.1 := by
  simp only [addTableMatrix, Matrix.of_apply]
  split_ifs with h <;> simp only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, h]

private lemma card_rowSupport_addTableMatrix (N : ℕ) [NeZero N] (p : ZMod N × ZMod N) :
    (rowSupport (addTableMatrix N) p).card = 3 := by
  have hbij : rowSupport (addTableMatrix N) p =
      Finset.univ.image fun c : Fin 3 => (c, addCoord N p c) := by
    ext ⟨c, x⟩
    simp only [mem_rowSupport, addTableMatrix_ne_zero_iff, Finset.mem_image, Finset.mem_univ,
      true_and, Prod.mk.injEq]
    exact ⟨fun h => ⟨c, rfl, h.symm⟩, fun ⟨_, hc, hx⟩ => hc ▸ hx.symm⟩
  rw [hbij, Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, Finset.card_fin]

private lemma card_colSupport_addTableMatrix (N : ℕ) [NeZero N] (j : Fin 3 × ZMod N) :
    (colSupport (addTableMatrix N) j).card = N := by
  rcases j with ⟨c, x⟩
  let g : ZMod N → ZMod N × ZMod N := match c with
    | ⟨0, _⟩ => fun t => (x, t)
    | ⟨1, _⟩ => fun t => (t, x)
    | ⟨2, _⟩ => fun t => (t, x - t)
  have hbij : colSupport (addTableMatrix N) (c, x) = Finset.univ.image g := by
    ext ⟨a, b⟩
    simp only [mem_colSupport, addTableMatrix_ne_zero_iff, Finset.mem_image, Finset.mem_univ,
      true_and]
    fin_cases c <;> simp only [addCoord, g, Prod.mk.injEq]
    · exact ⟨fun h => ⟨b, h, rfl⟩, fun ⟨_, h1, _⟩ => h1⟩
    · exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, _, h2⟩ => h2⟩
    · exact ⟨fun h => ⟨a, rfl, (eq_sub_of_add_eq' h.symm).symm⟩,
        fun ⟨_, h1, h2⟩ => by rw [← h1, ← h2, add_sub_cancel]⟩
  have hinj : Function.Injective g := fun t₁ t₂ h => by
    fin_cases c <;> simp only [g, Prod.mk.injEq] at h
    · exact h.2
    · exact h.1
    · exact h.1
  rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]

/-- Every `addTableMatrix N` (`NeZero N`) is a `(3, N, t)`-design matrix for all `1 ≤ t`. -/
theorem isDesignMatrix_addTableMatrix (N : ℕ) [NeZero N] {t : ℕ} (ht : 1 ≤ t) :
    IsDesignMatrix (addTableMatrix N) 3 N t where
  row_support_le p := (card_rowSupport_addTableMatrix N p).le
  col_support_ge j := (card_colSupport_addTableMatrix N j).ge
  col_inter_le j₁ j₂ hne := (Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => by
    rcases (mem_colInterSupport _ _ _ _).mp hp₁ with ⟨h11, h12⟩
    rcases (mem_colInterSupport _ _ _ _).mp hp₂ with ⟨h21, h22⟩
    rw [addTableMatrix_ne_zero_iff] at h11 h12 h21 h22
    rcases j₁ with ⟨c₁, x₁⟩; rcases j₂ with ⟨c₂, x₂⟩
    fin_cases c₁ <;> fin_cases c₂ <;>
      simp only [addCoord] at h11 h12 h21 h22
    · exact absurd (congrArg (Prod.mk _) (h11.trans h12.symm)) hne
    · exact Prod.ext (h11.symm.trans h21) (h12.symm.trans h22)
    · have h1 : p₁.1 = p₂.1 := h11.symm.trans h21
      exact Prod.ext h1 (add_left_cancel (h1 ▸ (h12.symm.trans h22)))
    · exact Prod.ext (h12.symm.trans h22) (h11.symm.trans h21)
    · exact absurd (congrArg (Prod.mk _) (h11.trans h12.symm)) hne
    · have h2 : p₁.2 = p₂.2 := h11.symm.trans h21
      exact Prod.ext (add_right_cancel (h2 ▸ (h12.symm.trans h22))) h2
    · have h1 : p₁.1 = p₂.1 := h12.symm.trans h22
      exact Prod.ext h1 (add_left_cancel (h1 ▸ (h11.symm.trans h21)))
    · have h2 : p₁.2 = p₂.2 := h12.symm.trans h22
      exact Prod.ext (add_right_cancel (h2 ▸ (h11.symm.trans h21))) h2
    · exact absurd (congrArg (Prod.mk _) (h11.trans h12.symm)) hne).trans ht

/-- Every `addTableMatrix N` (`NeZero N`) satisfies Property-S (via uniform support weight `1 / 3`).
-/
theorem hasPropertyS_addTableMatrix (N : ℕ) [NeZero N] : HasPropertyS (addTableMatrix N) := by
  classical
  have hNpos : 0 < N := NeZero.pos N
  have hm : 0 < Fintype.card (ZMod N × ZMod N) := by
    rw [Fintype.card_prod, ZMod.card]; exact Nat.mul_pos hNpos hNpos
  have hn : 0 < Fintype.card (Fin 3 × ZMod N) := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]; exact Nat.mul_pos (by norm_num) hNpos
  rw [hasPropertyS_iff_exists_balanced_support hm hn]
  refine ⟨Matrix.of fun p j => (1 / 3 : ℝ) * addTableMatrix N p j,
    fun p j => by simp only [Matrix.of_apply, addTableMatrix]; split_ifs <;> norm_num,
    fun p j h0 => by simp only [Matrix.of_apply, h0, mul_zero], fun p => ?_, fun j => ?_⟩
  · have hsum : ∑ j : Fin 3 × ZMod N, addTableMatrix N p j = 3 := by
      have h1 : ∀ j, addTableMatrix N p j = if j ∈ rowSupport (addTableMatrix N) p then 1 else 0 :=
        fun j => by
          by_cases h : j.2 = addCoord N p j.1 <;>
            simp only [mem_rowSupport, addTableMatrix, Matrix.of_apply,
              h, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ↓reduceIte]
      simp_rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact_mod_cast card_rowSupport_addTableMatrix N p
    simp only [Matrix.of_apply, ← Finset.mul_sum, hsum]; norm_num
  · have hsum : ∑ p : ZMod N × ZMod N, addTableMatrix N p j = (N : ℝ) := by
      have h1 : ∀ p, addTableMatrix N p j = if p ∈ colSupport (addTableMatrix N) j then 1 else 0 :=
        fun p => by
          by_cases h : j.2 = addCoord N p j.1 <;>
            simp only [mem_colSupport, addTableMatrix, Matrix.of_apply,
              h, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ↓reduceIte]
      simp_rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact_mod_cast card_colSupport_addTableMatrix N j
    simp only [Matrix.of_apply, ← Finset.mul_sum, hsum, Fintype.card_prod, Fintype.card_fin,
      ZMod.card, Nat.cast_mul, Nat.cast_ofNat]
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    field_simp [hNR]

/-- Joint non-vacuity witness at `N = 20` (`400 × 60` addition-table design matrix): exercises
`exists_l2_scaling_of_propertyS`, Theorem 1.3 (`54 ≤ rank`), Corollary 1.4 (`42 ≤ rank`), and
Lemma 2.10 (`6 ≤ rank`). -/
example :
    (∃ A' : Matrix (ZMod 20 × ZMod 20) (Fin 3 × ZMod 20) ℝ,
        IsRowColScaling (addTableMatrix 20) A' ∧
        (∀ p, ∑ j, A' p j ^ 2 ≤ 1 + (1 / 10 : ℝ)) ∧
        (∀ j, (400 : ℝ) / 60 - (1 / 10 : ℝ) ≤ ∑ p, A' p j ^ 2)) ∧
      54 ≤ (addTableMatrix 20).rank ∧ 42 ≤ (addTableMatrix 20).rank ∧
      6 ≤ (addTableMatrix 20).rank := by
  have hS : HasPropertyS (addTableMatrix 20) := hasPropertyS_addTableMatrix 20
  have hD1 : IsDesignMatrix (addTableMatrix 20) 3 20 1 :=
    isDesignMatrix_addTableMatrix 20 le_rfl
  have hD3 : IsDesignMatrix (addTableMatrix 20) 3 20 3 :=
    isDesignMatrix_addTableMatrix 20 (by norm_num)
  obtain ⟨A', hA'S, hrow, hcol⟩ := exists_l2_scaling_of_propertyS
    (hm := by rw [Fintype.card_prod, ZMod.card]; decide)
    (hn := by rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]; decide)
    hS (ε := 1 / 10) (by norm_num)
  have h13 := rank_ge_of_isDesignMatrix_mt (addTableMatrix 20) (by norm_num) hD1
  have h14 := rank_ge_of_isDesignMatrix (addTableMatrix 20) (by norm_num) hD1
  have h210 := rank_ge_of_isDesignMatrix_three_three (addTableMatrix 20) (by norm_num) hD3
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card] at h13
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card] at h14 h210
  refine ⟨⟨A', hA'S, hrow, fun j => ?_⟩, ?_, ?_, ?_⟩
  · have hj := hcol j
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card] at hj
    norm_num at hj ⊢
    exact hj
  · by_contra hlt
    have : (addTableMatrix 20).rank ≤ 53 := by omega
    cast_linarith [h13, this]
  · by_contra hlt
    have : (addTableMatrix 20).rank ≤ 41 := by omega
    cast_linarith [h14, this]
  · by_contra hlt
    have : (addTableMatrix 20).rank ≤ 5 := by omega
    cast_linarith [h210, this]

end Cslib.LinearAlgebra.Tests
