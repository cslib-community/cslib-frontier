/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RepresentationTheory.Irreducible

import CslibFrontier.Foundations.GroupTheory.HallSubgroupsAndPSL2Dichotomy
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Frobenius Theorem on Minimal Nontrivial and Faithful Irrep Dimensions of `SL₂(F)`

This module establishes the sharp Frobenius–Schur representation dimension theory for
`Matrix.SpecialLinearGroup (Fin 2) F` across **every** finite field `F` of odd characteristic
(`ringChar F ≠ 2`, cardinality `q = Fintype.card F`) and **every** algebraically closed field `K`
with `(2 : K) ≠ 0` and `(ringChar F : K) ≠ 0` (in particular, all algebraically closed
characteristic-zero fields `K` and all cross-characteristic fields `char K ∉ {2, char F}`),
strictly without `Real` or `Complex` (`assert_not_exists Real`, `assert_not_exists Complex`).

## Main definitions

* `Cslib.RepresentationTheory.sl2MinNontrivialIrrepDim`: minimal dimension `d` of a nontrivial
  irreducible `K`-representation of `SL₂(F)`.
* `Cslib.RepresentationTheory.sl2MinFaithfulIrrepDim`: minimal dimension `d` of a faithful
  irreducible `K`-representation of `SL₂(F)`.
* `Cslib.RepresentationTheory.sl2MinEvenNontrivialIrrepDim`: minimal dimension `d` of a nontrivial
  even (`ρ (-1) = 1`, factoring through `PSL₂(F)`) irreducible `K`-representation of `SL₂(F)`.

## Main results

1. **Universal faithfulness criterion (`sl2_injective_iff_neg_one_ne_one`):** for every finite field
   `F` with `ringChar F ≠ 2` and any group homomorphism `φ : SL₂(F) →* H`,
   `Function.Injective φ ↔ φ (-1) ≠ 1`.
2. **Cross-characteristic Frobenius lower bound & central-sign rigidity:**
   * `sl2_nontrivial_finrank_ge`: every nontrivial finite-dimensional `K`-representation of `SL₂(F)`
     with `(ringChar F : K) ≠ 0` has dimension at least `(q - 1) / 2`.
   * `sl2_neg_one_of_finrank_eq_half_sub_one`: every nontrivial `K`-representation of exact
     dimension `(q - 1) / 2` satisfies `ρ (-1) = (-1) ^ ((q - 1) / 2 - 1) • 1`.
   * `sl2_odd_central_finrank_ge_half_add_one`: when `q % 4 = 3`, every `K`-representation with
     `ρ (-1) ≠ 1` (in particular every faithful rep) has dimension at least `(q + 1) / 2`.
   * `sl2_even_central_nontrivial_finrank_ge_half_add_one`: when `q % 4 = 1` and `(2 : K) ≠ 0`,
     every nontrivial even representation (`ρ (-1) = 1`) has dimension at least `(q + 1) / 2`.
3. **Sharp Weil half-representations (`exists_sl2_irred_half_sub_one`,
   `exists_sl2_irred_half_add_one`):** constructing the finite-field Weil representation on `F → K`
   directly from a nontrivial additive character and quadratic Gauss sum, its odd and even parity
   subrepresentations yield irreducible `K`-representations of exact dimensions `(q - 1) / 2` and
   `(q + 1) / 2` with exact central signs.
4. **Exact minimum irrep dimensions (`sl2MinNontrivialIrrepDim_eq`, `sl2MinFaithfulIrrepDim_eq`,
   `sl2MinEvenNontrivialIrrepDim_eq`, and prime-field `frobenius_sl2_zmod_min_irrep_dims`):**
   * `sl2MinNontrivialIrrepDim K F = (q - 1) / 2`,
   * `sl2MinFaithfulIrrepDim K F = if q % 4 = 3 then (q + 1) / 2 else (q - 1) / 2`,
   * `sl2MinEvenNontrivialIrrepDim K F = if q % 4 = 1 then (q + 1) / 2 else (q - 1) / 2`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.RepresentationTheory

open Finset
open scoped BigOperators Matrix

universe u v w

/-! ### Part 1. Elementary `SL₂(F)` Generators, Center, and Faithfulness Criterion -/

section SL2Generators

private lemma two_ne_zero_of_ringChar_ne_two {F : Type v} [Field F]
    (hF : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa only [Nat.cast_ofNat] using h2)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hz
  · exact hF ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  · rw [hz, zero_dvd_iff] at hdvd
    omega

private lemma neg_one_ne_one_of_ringChar_ne_two {F : Type v} [Field F]
    (hF : ringChar F ≠ 2) : (-1 : F) ≠ 1 := by
  intro h
  apply two_ne_zero_of_ringChar_ne_two hF
  have h1 : (1 : F) + 1 = 0 := by linear_combination -h
  simpa only [one_add_one_eq_two] using h1

private lemma sl2_neg_one_ne_one {F : Type v} [Field F]
    (hF : ringChar F ≠ 2) : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.neg_apply, Matrix.one_apply_eq] at h00
  exact neg_one_ne_one_of_ringChar_ne_two hF h00

private lemma ringChar_prime_of_fintype_field (F : Type v) [Field F] [Finite F] :
    (ringChar F).Prime := by
  let _ : Fintype F := Fintype.ofFinite F
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨_, hp, _⟩ := FiniteField.card F (ringChar F)
  exact hp

private lemma card_ge_three_of_ringChar_ne_two (F : Type v) [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) : 3 ≤ Fintype.card F := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  omega

private lemma ringChar_ne_two_of_card_mod_four {F : Type v} [Field F] [Fintype F]
    (hodd : Fintype.card F % 2 = 1) : ringChar F ≠ 2 := by
  intro h2
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨n, _, hcard⟩ := FiniteField.card F (ringChar F)
  rw [h2] at hcard
  have heven : 2 ∣ Fintype.card F := by
    rw [hcard]; exact dvd_pow_self 2 (PNat.ne_zero n)
  omega

private lemma sl2_ext {F : Type v} [Field F] {g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) F}
    (h00 : g₁.val 0 0 = g₂.val 0 0) (h01 : g₁.val 0 1 = g₂.val 0 1)
    (h10 : g₁.val 1 0 = g₂.val 1 0) (h11 : g₁.val 1 1 = g₂.val 1 1) : g₁ = g₂ := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private def sl2Mk {F : Type v} [Field F] (a b c d : F) (h : a * d - b * c = 1) :
    Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

private lemma sl2Mk_00 {F : Type v} [Field F] (a b c d : F) (h : a * d - b * c = 1) :
    (sl2Mk a b c d h).val 0 0 = a := rfl

private lemma sl2Mk_01 {F : Type v} [Field F] (a b c d : F) (h : a * d - b * c = 1) :
    (sl2Mk a b c d h).val 0 1 = b := rfl

private lemma sl2Mk_10 {F : Type v} [Field F] (a b c d : F) (h : a * d - b * c = 1) :
    (sl2Mk a b c d h).val 1 0 = c := rfl

private lemma sl2Mk_11 {F : Type v} [Field F] (a b c d : F) (h : a * d - b * c = 1) :
    (sl2Mk a b c d h).val 1 1 = d := rfl

private lemma sl2_one_00 {F : Type v} [Field F] :
    (1 : Matrix.SpecialLinearGroup (Fin 2) F).val 0 0 = 1 := Matrix.one_apply_eq 0

private lemma sl2_one_01 {F : Type v} [Field F] :
    (1 : Matrix.SpecialLinearGroup (Fin 2) F).val 0 1 = 0 :=
  Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)

private lemma sl2_one_10 {F : Type v} [Field F] :
    (1 : Matrix.SpecialLinearGroup (Fin 2) F).val 1 0 = 0 :=
  Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)

private lemma sl2_one_11 {F : Type v} [Field F] :
    (1 : Matrix.SpecialLinearGroup (Fin 2) F).val 1 1 = 1 := Matrix.one_apply_eq 1

private lemma sl2_neg_one_00 {F : Type v} [Field F] :
    (-1 : Matrix.SpecialLinearGroup (Fin 2) F).val 0 0 = -1 := by
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, sl2_one_00]

private lemma sl2_neg_one_01 {F : Type v} [Field F] :
    (-1 : Matrix.SpecialLinearGroup (Fin 2) F).val 0 1 = 0 := by
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, sl2_one_01, neg_zero]

private lemma sl2_neg_one_10 {F : Type v} [Field F] :
    (-1 : Matrix.SpecialLinearGroup (Fin 2) F).val 1 0 = 0 := by
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, sl2_one_10, neg_zero]

private lemma sl2_neg_one_11 {F : Type v} [Field F] :
    (-1 : Matrix.SpecialLinearGroup (Fin 2) F).val 1 1 = -1 := by
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, sl2_one_11]

private def sl2U {F : Type v} [Field F] (b : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  sl2Mk 1 b 0 1 (by ring)

private def sl2L {F : Type v} [Field F] (b : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  sl2Mk 1 0 b 1 (by ring)

private def sl2D {F : Type v} [Field F] (a : Fˣ) : Matrix.SpecialLinearGroup (Fin 2) F :=
  sl2Mk (a : F) 0 0 ((a⁻¹ : Fˣ) : F) (by rw [zero_mul, sub_zero, Units.mul_inv])

private def sl2W {F : Type v} [Field F] : Matrix.SpecialLinearGroup (Fin 2) F :=
  sl2Mk 0 (-1) 1 0 (by ring)

private lemma sl2U_zero {F : Type v} [Field F] : sl2U (0 : F) = 1 :=
  sl2_ext rfl rfl rfl rfl

private lemma sl2U_add {F : Type v} [Field F] (b₁ b₂ : F) :
    sl2U (b₁ + b₂) = sl2U b₁ * sl2U b₂ := by
  refine sl2_ext ?_ ?_ ?_ ?_ <;>
    simp only [sl2U, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      sl2Mk_00, sl2Mk_01, sl2Mk_10, sl2Mk_11] <;> ring

private lemma sl2W_inv_eq {F : Type v} [Field F] :
    (sl2W : Matrix.SpecialLinearGroup (Fin 2) F)⁻¹ = sl2Mk 0 1 (-1) 0 (by ring) := by
  have hmul : (sl2W : Matrix.SpecialLinearGroup (Fin 2) F) * sl2Mk 0 1 (-1) 0 (by ring) = 1 := by
    refine sl2_ext ?_ ?_ ?_ ?_ <;>
      simp only [sl2W, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        sl2Mk_00, sl2Mk_01, sl2Mk_10, sl2Mk_11, sl2_one_00, sl2_one_01, sl2_one_10, sl2_one_11] <;>
      ring
  exact mul_left_cancel ((mul_inv_cancel sl2W).trans hmul.symm)

private lemma sl2L_eq_conj_sl2U {F : Type v} [Field F] (b : F) :
    sl2L b = sl2W * sl2U (-b) * sl2W⁻¹ := by
  rw [sl2W_inv_eq]
  refine sl2_ext ?_ ?_ ?_ ?_ <;>
    simp only [sl2L, sl2W, sl2U, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, sl2Mk_00, sl2Mk_01, sl2Mk_10, sl2Mk_11] <;> ring

private lemma sl2D_mul {F : Type v} [Field F] (a₁ a₂ : Fˣ) :
    sl2D (a₁ * a₂) = sl2D a₁ * sl2D a₂ := by
  refine sl2_ext ?_ ?_ ?_ ?_ <;>
    simp only [sl2D, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      sl2Mk_00, sl2Mk_01, sl2Mk_10, sl2Mk_11, Units.val_mul, mul_inv_rev] <;> ring

private lemma sl2D_one {F : Type v} [Field F] : sl2D (1 : Fˣ) = 1 :=
  sl2_ext rfl rfl rfl (by simp only [sl2D, sl2Mk_11, inv_one, Units.val_one, sl2_one_11])

private lemma sl2D_pow {F : Type v} [Field F] (a : Fˣ) (n : ℕ) :
    sl2D a ^ n = sl2D (a ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sl2D_one]
  | succ k ih => rw [pow_succ, pow_succ, ih, ← sl2D_mul]

private lemma sl2D_neg_one {F : Type v} [Field F] : sl2D (-1 : Fˣ) = -1 := by
  refine sl2_ext ?_ ?_ ?_ ?_ <;>
    simp only [sl2D, sl2Mk_00, sl2Mk_01, sl2Mk_10, sl2Mk_11, sl2_neg_one_00, sl2_neg_one_01,
      sl2_neg_one_10, sl2_neg_one_11, inv_neg, inv_one, Units.val_neg, Units.val_one]

private lemma sl2U_mul_sl2D {F : Type v} [Field F] (a : Fˣ) (b : F) :
    sl2U b * sl2D a = sl2D a * sl2U ((((a⁻¹ : Fˣ) : F) ^ 2) * b) := by
  have hinv : (a : F) * ((a⁻¹ : Fˣ) : F) = 1 := Units.mul_inv a
  refine sl2_ext ?_ ?_ ?_ ?_ <;>
    simp only [sl2U, sl2D, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      sl2Mk_00, sl2Mk_01, sl2Mk_10, sl2Mk_11]
  · ring
  · linear_combination -b * ((a⁻¹ : Fˣ) : F) * hinv
  · ring
  · ring

private lemma sl2U_mul_sl2D_pow {F : Type v} [Field F] (a : Fˣ) (k : ℕ) (b : F) :
    sl2U b * sl2D a ^ k = sl2D a ^ k * sl2U ((((a⁻¹ : Fˣ) : F) ^ (2 * k)) * b) := by
  rw [sl2D_pow, sl2U_mul_sl2D (a ^ k) b]
  congr 2
  rw [← inv_pow, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm k 2]

private lemma sl2_upper_diag_inv {F : Type v} [Field F]
    {g : Matrix.SpecialLinearGroup (Fin 2) F} (hc : g.val 1 0 = 0) :
    g.val 0 0 ≠ 0 ∧ g.val 1 1 = (g.val 0 0)⁻¹ := by
  have hd : g.val 0 0 * g.val 1 1 = 1 := by
    have h := g.property; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at h; exact h
  have ha : g.val 0 0 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hd; exact zero_ne_one hd
  exact ⟨ha, eq_inv_of_mul_eq_one_right hd⟩

private lemma sl2_bruhat_decomp {F : Type v} [Field F] (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    ∃ (b₁ b₂ b₃ b₄ : F), g = sl2U b₁ * sl2L b₂ * sl2U b₃ * sl2L b₄ := by
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    have h := g.property; rw [Matrix.det_fin_two] at h; exact h
  by_cases hc : g.val 1 0 ≠ 0
  · refine ⟨(g.val 0 0 - 1) * (g.val 1 0)⁻¹, g.val 1 0, (g.val 1 1 - 1) * (g.val 1 0)⁻¹, 0, ?_⟩
    refine sl2_ext ?_ ?_ ?_ ?_ <;>
      simp only [sl2U, sl2L, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        sl2Mk_00, sl2Mk_01, sl2Mk_10, sl2Mk_11]
    · field_simp [hc]; ring
    · field_simp [hc]; linear_combination -hdet
    · ring
    · field_simp [hc]; ring
  · push Not at hc
    obtain ⟨ha, hd_inv⟩ := sl2_upper_diag_inv hc
    refine ⟨g.val 0 1 * g.val 0 0 + g.val 0 0 - 1, 1, g.val 1 1 - 1, -g.val 0 0, ?_⟩
    refine sl2_ext ?_ ?_ ?_ ?_ <;>
      simp only [sl2U, sl2L, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        sl2Mk_00, sl2Mk_01, sl2Mk_10, sl2Mk_11, hd_inv]
    · field_simp [ha]; ring
    · field_simp [ha]; ring
    · rw [hc]; field_simp [ha]; ring
    · field_simp [ha]; ring

private lemma sl2_nontrivial_on_sl2U {F : Type v} [Field F] {H : Type w} [Monoid H]
    (φ : Matrix.SpecialLinearGroup (Fin 2) F →* H) (hnt : ∃ g, φ g ≠ 1) :
    ∃ b : F, φ (sl2U b) ≠ 1 := by
  by_contra hall
  push Not at hall
  have hL : ∀ b : F, φ (sl2L b) = 1 := fun b => by
    rw [sl2L_eq_conj_sl2U, map_mul, map_mul, hall (-b), mul_one, ← map_mul, mul_inv_cancel, map_one]
  obtain ⟨g, hg⟩ := hnt
  obtain ⟨b₁, b₂, b₃, b₄, rfl⟩ := sl2_bruhat_decomp g
  apply hg
  simp only [map_mul, hall, hL, mul_one]

private lemma sl2_mem_center_iff {F : Type v} [Field F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hg
    have hU : g * sl2U 1 = sl2U 1 * g := (Subgroup.mem_center_iff.mp hg (sl2U 1)).symm
    have hL : g * sl2L 1 = sl2L 1 * g := (Subgroup.mem_center_iff.mp hg (sl2L 1)).symm
    have hU01 := congrFun (congrFun (congrArg Subtype.val hU) 0) 1
    have hU11 := congrFun (congrFun (congrArg Subtype.val hU) 1) 1
    have hL00 := congrFun (congrFun (congrArg Subtype.val hL) 0) 0
    simp only [sl2U, sl2L, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      sl2Mk_00, sl2Mk_01, sl2Mk_10, sl2Mk_11] at hU01 hU11 hL00
    have h10 : g.val 1 0 = 0 := by linear_combination hU11
    have h01 : g.val 0 1 = 0 := by linear_combination hL00
    have hdiag : g.val 0 0 = g.val 1 1 := by linear_combination hU01
    have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
      have h := g.property; rw [Matrix.det_fin_two] at h; exact h
    have hsq : g.val 0 0 ^ 2 = 1 := by
      rw [h10, h01, mul_zero, sub_zero, ← hdiag] at hdet
      simpa only [sq] using hdet
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · left
      exact sl2_ext (h1.trans sl2_one_00.symm) (h01.trans sl2_one_01.symm)
        (h10.trans sl2_one_10.symm) ((hdiag.symm.trans h1).trans sl2_one_11.symm)
    · right
      exact sl2_ext (hm1.trans sl2_neg_one_00.symm) (h01.trans sl2_neg_one_01.symm)
        (h10.trans sl2_neg_one_10.symm) ((hdiag.symm.trans hm1).trans sl2_neg_one_11.symm)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro h
      rw [mul_neg, mul_one, neg_mul, one_mul]

private lemma sl2_sq_eq_neg_one_of_trace_zero {F : Type v} [Field F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) (htr : g.val 0 0 + g.val 1 1 = 0) :
    g ^ 2 = -1 := by
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    have h := g.property; rw [Matrix.det_fin_two] at h; exact h
  refine sl2_ext ?_ ?_ ?_ ?_ <;>
    simp only [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      sl2_neg_one_00, sl2_neg_one_01, sl2_neg_one_10, sl2_neg_one_11]
  · linear_combination g.val 0 0 * htr - hdet
  · linear_combination g.val 0 1 * htr
  · linear_combination g.val 1 0 * htr
  · linear_combination g.val 1 1 * htr - hdet

private lemma sl2_cube_eq_neg_one_of_trace_one {F : Type v} [Field F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) (htr : g.val 0 0 + g.val 1 1 = 1) :
    g ^ 3 = -1 := by
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    have h := g.property; rw [Matrix.det_fin_two] at h; exact h
  have h00 : (g * g).val 0 0 = g.val 0 0 - 1 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination g.val 0 0 * htr - hdet
  have h01 : (g * g).val 0 1 = g.val 0 1 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination g.val 0 1 * htr
  have h10 : (g * g).val 1 0 = g.val 1 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination g.val 1 0 * htr
  have h11 : (g * g).val 1 1 = g.val 1 1 - 1 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination g.val 1 1 * htr - hdet
  refine sl2_ext ?_ ?_ ?_ ?_ <;>
    rw [pow_succ, sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [h00, h01, sl2_neg_one_00]; linear_combination g.val 0 0 * htr - hdet
  · rw [h00, h01, sl2_neg_one_01]; linear_combination g.val 0 1 * htr
  · rw [h10, h11, sl2_neg_one_10]; linear_combination g.val 1 0 * htr
  · rw [h10, h11, sl2_neg_one_11]; linear_combination g.val 1 1 * htr - hdet

private lemma field_card_three_props {F : Type v} [Field F] [Fintype F]
    (h3 : Fintype.card F = 3) :
    (3 : F) = 0 ∧ ∀ x : F, x = 0 ∨ x = 1 ∨ x = -1 := by
  classical
  have h3_zero : (3 : F) = 0 := by
    have : CharP F (ringChar F) := ringChar.charP F
    obtain ⟨n, hprime, hcard⟩ := FiniteField.card F (ringChar F)
    have hdvd : ringChar F ∣ 3 := by
      rw [← h3, hcard]; exact dvd_pow_self _ (PNat.ne_zero n)
    have hch3 : ringChar F = 3 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp hdvd
    simpa only [Nat.cast_ofNat] using (ringChar.spec F 3).mpr (by rw [hch3])
  have hne : (1 : F) ≠ -1 := by
    intro h
    have h2 : (2 : F) = 0 := by
      have : (1 : F) + 1 = 0 := by linear_combination h
      simpa only [one_add_one_eq_two] using this
    exact one_ne_zero (by linear_combination h3_zero - h2 : (1 : F) = 0)
  have hS : ({0, 1, -1} : Finset F) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have h01 : (0 : F) ≠ 1 := zero_ne_one
    have h0m1 : (0 : F) ≠ -1 := fun h => one_ne_zero (neg_eq_zero.mp h.symm)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, h3]
    · simp only [Finset.mem_singleton]; exact hne
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h0m1⟩
  refine ⟨h3_zero, fun x => ?_⟩
  have hx : x ∈ ({0, 1, -1} : Finset F) := hS.symm ▸ Finset.mem_univ x
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx

private lemma sl2_neg_one_mem_commutator_of_card_three {F : Type v} [Field F] [Fintype F]
    (h3 : Fintype.card F = 3) :
    (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ∈
      commutator (Matrix.SpecialLinearGroup (Fin 2) F) := by
  have h3z : (3 : F) = 0 := (field_card_three_props h3).left
  let B : Matrix.SpecialLinearGroup (Fin 2) F := sl2Mk 1 1 1 (-1) (by linear_combination -h3z)
  have hBinv : B⁻¹ = -B := by
    have hmul : B * (-B) = 1 := by
      refine sl2_ext ?_ ?_ ?_ ?_ <;>
        simp only [B, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
          Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, sl2Mk_00, sl2Mk_01, sl2Mk_10,
          sl2Mk_11, sl2_one_00, sl2_one_01, sl2_one_10, sl2_one_11]
      · linear_combination -h3z
      · ring
      · ring
      · linear_combination -h3z
    exact mul_left_cancel ((mul_inv_cancel B).trans hmul.symm)
  have hcomm : sl2W * B * (sl2W : Matrix.SpecialLinearGroup (Fin 2) F)⁻¹ * B⁻¹ = -1 := by
    rw [hBinv, sl2W_inv_eq]
    refine sl2_ext ?_ ?_ ?_ ?_ <;>
      simp only [sl2W, B, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, sl2Mk_00, sl2Mk_01, sl2Mk_10,
        sl2Mk_11, sl2_neg_one_00, sl2_neg_one_01, sl2_neg_one_10, sl2_neg_one_11]
    · linear_combination h3z
    · ring
    · ring
    · linear_combination h3z
  rw [commutator_eq_closure]
  exact Subgroup.subset_closure ⟨sl2W, B, hcomm⟩

private lemma sl2_neg_one_mem_normal_of_card_three {F : Type v} [Field F] [Fintype F]
    (h3 : Fintype.card F = 3) {N : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)}
    [hN : N.Normal] {g : Matrix.SpecialLinearGroup (Fin 2) F} (hgN : g ∈ N) (hg1 : g ≠ 1) :
    (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ∈ N := by
  obtain ⟨h3z, hall⟩ := field_card_three_props h3
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    have h := g.property; rw [Matrix.det_fin_two] at h; exact h
  rcases hall (g.val 0 0 + g.val 1 1) with ht0 | ht1 | htm1
  · rw [← sl2_sq_eq_neg_one_of_trace_zero g ht0]; exact N.pow_mem hgN 2
  · rw [← sl2_cube_eq_neg_one_of_trace_one g ht1]; exact N.pow_mem hgN 3
  · by_cases hc : g.val 1 0 = 0
    · have had : g.val 0 0 * g.val 1 1 = 1 := by linear_combination hdet + g.val 0 1 * hc
      have ha1 : g.val 0 0 = 1 := by
        rcases hall (g.val 0 0) with h0 | h1 | hm1
        · exfalso; rw [h0, zero_mul] at had; exact zero_ne_one had
        · exact h1
        · exfalso
          have hd0 : g.val 1 1 = 0 := by linear_combination htm1 - hm1
          rw [hd0, mul_zero] at had; exact zero_ne_one had
      have hd1 : g.val 1 1 = 1 := by linear_combination htm1 - ha1 - h3z
      have hb_ne : g.val 0 1 ≠ 0 := fun hb0 =>
        hg1 (sl2_ext (ha1.trans sl2_one_00.symm) (hb0.trans sl2_one_01.symm)
          (hc.trans sl2_one_10.symm) (hd1.trans sl2_one_11.symm))
      have hbsq : g.val 0 1 ^ 2 = 1 := by
        rcases hall (g.val 0 1) with h0 | h1 | hm1
        · exact absurd h0 hb_ne
        · rw [h1, one_pow]
        · rw [hm1, neg_one_sq]
      let k := g * (sl2W * g * sl2W⁻¹)
      have hkN : k ∈ N := N.mul_mem hgN (hN.conj_mem g hgN sl2W)
      have htr_k : k.val 0 0 + k.val 1 1 = 1 := by
        dsimp only [k]
        rw [sl2W_inv_eq]
        simp only [sl2W, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          sl2Mk_00, sl2Mk_01, sl2Mk_10, sl2Mk_11, ha1, hc, hd1]
        linear_combination -hbsq
      rw [← sl2_cube_eq_neg_one_of_trace_one k htr_k]
      exact N.pow_mem hkN 3
    · have hcsq : g.val 1 0 ^ 2 = 1 := by
        rcases hall (g.val 1 0) with h0 | h1 | hm1
        · exact absurd h0 hc
        · rw [h1, one_pow]
        · rw [hm1, neg_one_sq]
      have hUinv : (sl2U (1 : F))⁻¹ = sl2U (-1 : F) := by
        apply mul_left_cancel (a := sl2U (1 : F))
        rw [mul_inv_cancel, ← sl2U_add, add_neg_cancel, sl2U_zero]
      let k := g * (sl2U 1 * g * (sl2U 1)⁻¹)
      have hkN : k ∈ N := N.mul_mem hgN (hN.conj_mem g hgN (sl2U 1))
      have htr_k : k.val 0 0 + k.val 1 1 = 1 := by
        dsimp only [k]
        rw [hUinv]
        simp only [sl2U, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          sl2Mk_00, sl2Mk_01, sl2Mk_10, sl2Mk_11]
        linear_combination (g.val 0 0 + g.val 1 1 - 1) * htm1 - 2 * hdet - hcsq - h3z
      rw [← sl2_cube_eq_neg_one_of_trace_one k htr_k]
      exact N.pow_mem hkN 3

private lemma sl2_commutator_le_ker_of_map_proj_eq_top {F : Type v} [Field F]
    {H : Type w} [Group H] (φ : Matrix.SpecialLinearGroup (Fin 2) F →* H)
    (hM_top : φ.ker.map (QuotientGroup.mk' (Subgroup.center
      (Matrix.SpecialLinearGroup (Fin 2) F))) = ⊤) :
    commutator (Matrix.SpecialLinearGroup (Fin 2) F) ≤ φ.ker := by
  let Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)
  let π : Matrix.SpecialLinearGroup (Fin 2) F →*
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) F := QuotientGroup.mk' Z
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨nx, hnx, hπx⟩ := Subgroup.mem_map.mp (hM_top.symm ▸ Subgroup.mem_top (π x))
  obtain ⟨ny, hny, hπy⟩ := Subgroup.mem_map.mp (hM_top.symm ▸ Subgroup.mem_top (π y))
  have hzx : nx⁻¹ * x ∈ Z := by
    have hker_eq : (QuotientGroup.mk' Z).ker = Z := QuotientGroup.ker_mk' Z
    rw [← hker_eq, MonoidHom.mem_ker, map_mul, map_inv]
    change (π nx)⁻¹ * π x = 1
    rw [hπx, inv_mul_cancel]
  have hφx : φ x = φ (nx⁻¹ * x) := by
    rw [map_mul, map_inv, MonoidHom.mem_ker.mp hnx, inv_one, one_mul]
  have hφy : φ y = φ (ny⁻¹ * y) := by
    rw [map_mul, map_inv, MonoidHom.mem_ker.mp hny, inv_one, one_mul]
  have hcomm_z : (nx⁻¹ * x) * (ny⁻¹ * y) = (ny⁻¹ * y) * (nx⁻¹ * x) :=
    (Subgroup.mem_center_iff.mp hzx (ny⁻¹ * y)).symm
  have hφ_comm : φ x * φ y = φ y * φ x := by
    calc
      φ x * φ y = φ (nx⁻¹ * x) * φ (ny⁻¹ * y) := by rw [hφx, hφy]
      _ = φ ((nx⁻¹ * x) * (ny⁻¹ * y)) := (φ.map_mul _ _).symm
      _ = φ ((ny⁻¹ * y) * (nx⁻¹ * x)) := by rw [hcomm_z]
      _ = φ (ny⁻¹ * y) * φ (nx⁻¹ * x) := φ.map_mul _ _
      _ = φ y * φ x := by rw [← hφx, ← hφy]
  rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def,
    map_mul, map_mul, map_mul, map_inv, map_inv, hφ_comm,
    mul_assoc (φ y), mul_inv_cancel, mul_one, mul_inv_cancel]

private lemma sl2_injective_iff_neg_one_ne_one_group {F : Type v} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {H : Type w} [Group H]
    (φ : Matrix.SpecialLinearGroup (Fin 2) F →* H) :
    Function.Injective φ ↔ φ (-1) ≠ 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  constructor
  · intro hinj h
    exact sl2_neg_one_ne_one hF (hinj (h.trans (map_one φ).symm))
  · intro hne
    rw [← MonoidHom.ker_eq_bot_iff]
    by_contra hker
    have hex : ∃ g ∈ φ.ker, g ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hker
      rw [Subgroup.eq_bot_iff_forall]
      exact hall
    obtain ⟨g, hg_mem, hg_ne1⟩ := hex
    by_cases h4 : 4 ≤ Fintype.card F
    · obtain ⟨hsimple_iff, _, _, hperf_iff, _⟩ :=
        Cslib.GroupTheory.HallAndPSL2.psl2_and_sl2_finite_field_dichotomy F
      have hsimple : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
        hsimple_iff.mpr h4
      have hperf : commutator (Matrix.SpecialLinearGroup (Fin 2) F) = ⊤ := hperf_iff.mpr h4
      let Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)
      let π : Matrix.SpecialLinearGroup (Fin 2) F →*
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) F := QuotientGroup.mk' Z
      let M : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := φ.ker.map π
      have hM_norm : M.Normal := ⟨fun m hm y => by
        obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hm
        obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective Z y
        exact Subgroup.mem_map.mpr
          ⟨z * x * z⁻¹, (MonoidHom.normal_ker φ).conj_mem x hx z, by
            rw [map_mul, map_mul, map_inv]⟩⟩
      have hM_ne_bot : M ≠ ⊥ := by
        intro hbot
        have hmem : π g ∈ M := Subgroup.mem_map_of_mem π hg_mem
        rw [hbot, Subgroup.mem_bot, ← MonoidHom.mem_ker, QuotientGroup.ker_mk' Z,
          sl2_mem_center_iff] at hmem
        rcases hmem with rfl | rfl
        · exact hg_ne1 rfl
        · exact hne (MonoidHom.mem_ker.mp hg_mem)
      have hM_top : M = ⊤ := (hsimple.eq_bot_or_eq_top_of_normal M).resolve_left hM_ne_bot
      have hcomm_le := sl2_commutator_le_ker_of_map_proj_eq_top φ hM_top
      rw [hperf] at hcomm_le
      exact hne (MonoidHom.mem_ker.mp (hcomm_le (Subgroup.mem_top _)))
    · have h3 : Fintype.card F = 3 := by
        have hge3 := card_ge_three_of_ringChar_ne_two F hF
        omega
      exact hne (MonoidHom.mem_ker.mp (sl2_neg_one_mem_normal_of_card_three h3 hg_mem hg_ne1))

/-- **Universal Faithfulness Criterion for `SL₂(F)`:** over every finite field `F` of odd
characteristic, a monoid homomorphism `φ : SL₂(F) →* H` (in particular, any `K`-representation)
is injective if and only if `φ (-1) ≠ 1`. -/
theorem sl2_injective_iff_neg_one_ne_one {F : Type v} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {H : Type w} [Monoid H]
    (φ : Matrix.SpecialLinearGroup (Fin 2) F →* H) :
    Function.Injective φ ↔ φ (-1) ≠ 1 := by
  let φu : Matrix.SpecialLinearGroup (Fin 2) F →* Hˣ := MonoidHom.toHomUnits φ
  have hinj_iff : Function.Injective φ ↔ Function.Injective φu := by
    constructor
    · intro h g₁ g₂ hEq
      exact h (congrArg Units.val hEq)
    · intro h g₁ g₂ hEq
      exact h (Units.ext hEq)
  have hne_iff : φ (-1) ≠ 1 ↔ φu (-1) ≠ 1 := by
    constructor
    · intro h h1; exact h (congrArg Units.val h1)
    · intro h h1; exact h (Units.ext h1)
  rw [hinj_iff, hne_iff]
  exact sl2_injective_iff_neg_one_ne_one_group hF φu

end SL2Generators

/-! ### Part 2. Cross-Characteristic Frobenius Lower Bound & Central-Sign Rigidity -/

section FrobeniusLowerBound

private lemma exists_primitive_root_of_prime {K : Type u} [Field K] [IsAlgClosed K]
    {p : ℕ} (hp : p.Prime) (hpK : (p : K) ≠ 0) :
    ∃ ζ : K, ζ ^ p = 1 ∧ ζ ≠ 1 := by
  let cycl : Polynomial K := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hdeg : cycl.degree ≠ 0 := by
    have hnat : cycl.natDegree = p - 1 := by
      have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
      have hsplit : cycl = (∑ i ∈ Finset.range (p - 1), Polynomial.X ^ i) +
          Polynomial.X ^ (p - 1) := by
        change (∑ i ∈ Finset.range p, (Polynomial.X : Polynomial K) ^ i) = _
        conv_lhs => rw [hp_eq, Finset.sum_range_succ]
      rw [hsplit, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow (p - 1)
      · rw [Polynomial.natDegree_X_pow]
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨by have := hp.two_le; omega, fun i hi => ?_⟩
        change (Polynomial.X ^ i : Polynomial K).natDegree < p - 1
        rw [Polynomial.natDegree_X_pow]
        exact Finset.mem_range.mp hi
    intro h0
    have hnd0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have := hp.two_le
    omega
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root cycl hdeg
  have hsum : ∑ i ∈ Finset.range p, ζ ^ i = 0 := by
    have h1 : Polynomial.evalRingHom ζ cycl = 0 := hζ_root
    rw [map_sum] at h1
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X] using h1
  have hne1 : ζ ≠ 1 := by
    intro h1
    rw [h1] at hsum
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    exact hpK hsum
  have hpow : ζ ^ p = 1 := by
    have hgeom : (ζ - 1) * ∑ i ∈ Finset.range p, ζ ^ i = ζ ^ p - 1 := by
      simpa only [mul_comm] using geom_sum_mul ζ p
    rw [hsum, mul_zero] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  exact ⟨ζ, hpow, hne1⟩

private structure NontrivialAddChar (F : Type v) [Field F] [Fintype F]
    (K : Type u) [Field K] where
  toFun : F → K
  map_zero' : toFun 0 = 1
  map_add' : ∀ x y : F, toFun (x + y) = toFun x * toFun y
  exists_ne_one' : ∃ x : F, toFun x ≠ 1

private lemma NontrivialAddChar.sum_mul_eq {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    {K : Type u} [Field K] (ψ : NontrivialAddChar F K) (y : F) :
    ∑ x : F, ψ.toFun (y * x) = if y = 0 then (Fintype.card F : K) else 0 := by
  by_cases hy : y = 0
  · subst hy
    simp only [zero_mul, ψ.map_zero', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ↓reduceIte]
  · simp only [hy, ↓reduceIte]
    obtain ⟨x₁, hx₁⟩ := ψ.exists_ne_one'
    let x₀ : F := y⁻¹ * x₁
    have hshift : ψ.toFun (y * x₀) * ∑ x : F, ψ.toFun (y * x) = ∑ x : F, ψ.toFun (y * x) := by
      rw [Finset.mul_sum]
      calc
        ∑ x : F, ψ.toFun (y * x₀) * ψ.toFun (y * x)
          = ∑ x : F, ψ.toFun (y * (x₀ + x)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_add, ψ.map_add']
        _ = ∑ x : F, ψ.toFun (y * x) :=
            Fintype.sum_equiv (Equiv.addLeft x₀) _ _ (fun _ => rfl)
    have hne : ψ.toFun (y * x₀) - 1 ≠ 0 := by
      have hmul : y * x₀ = x₁ := by dsimp only [x₀]; rw [← mul_assoc, mul_inv_cancel₀ hy, one_mul]
      rw [hmul]
      exact sub_ne_zero.mpr hx₁
    have hzero : (ψ.toFun (y * x₀) - 1) * ∑ x : F, ψ.toFun (y * x) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left hne

private lemma exists_nontrivialAddChar (F : Type v) [Field F] [Fintype F]
    (K : Type u) [Field K] [IsAlgClosed K] (hcharK : (ringChar F : K) ≠ 0) :
    Nonempty (NontrivialAddChar F K) := by
  let p := ringChar F
  have hp : p.Prime := ringChar_prime_of_fintype_field F
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := ringChar.charP F
  let _ : Algebra (ZMod p) F := (ZMod.castHom (dvd_refl p) F).toAlgebra
  obtain ⟨ζ, hζ_pow, hζ_ne1⟩ := exists_primitive_root_of_prime hp hcharK
  let e := Module.Basis.ofVectorSpace (ZMod p) F
  have hex_i : ∃ i, e.repr (1 : F) i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply (one_ne_zero : (1 : F) ≠ 0)
    apply e.repr.injective
    ext i
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact hall i
  obtain ⟨i₀, _⟩ := hex_i
  let φ : F →ₗ[ZMod p] ZMod p := e.coord i₀
  have hζ_add : ∀ a b : ZMod p, ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
    intro a b
    have hmod : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
    rw [hmod, ← pow_add]
    have hdiv := (Nat.div_add_mod (a.val + b.val) p).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hζ_pow, one_pow, one_mul]
  refine ⟨⟨fun x => ζ ^ (φ x).val, ?_, ?_, ?_⟩⟩
  · simp only [map_zero, ZMod.val_zero, pow_zero]
  · intro x y
    rw [map_add, hζ_add]
  · refine ⟨e i₀, ?_⟩
    have hφe : φ (e i₀) = 1 := by
      change e.repr (e i₀) i₀ = 1
      rw [Module.Basis.repr_self, Finsupp.single_eq_same]
    rw [hφe, ZMod.val_one p, pow_one]
    exact hζ_ne1

private lemma card_F_cast_ne_zero {F : Type v} [Field F] [Fintype F]
    {K : Type u} [Field K] (hcharK : (ringChar F : K) ≠ 0) :
    (Fintype.card F : K) ≠ 0 := by
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨n, _, hcard⟩ := FiniteField.card F (ringChar F)
  rw [hcard, Nat.cast_pow]
  exact pow_ne_zero (n : ℕ) hcharK

private lemma joint_eigenvector_eliminate_one {K : Type u} {V : Type w} {ι α : Type*}
    [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]
    (T : α → (V →ₗ[K] V)) (ψ : ι → α → K) (v : ι → V)
    (hv_eig : ∀ i a, T a (v i) = ψ i a • v i)
    {j r : ι} {t : Finset ι} (hr : r ∉ t) (hjr : j ≠ r) (a : α) (c : ι → K)
    (hc : ∑ k ∈ insert j (insert r t), c k • v k = 0) :
    ∑ k ∈ insert j t, ((ψ k a - ψ r a) * c k) • v k = 0 := by
  let c' : ι → K := fun k => (ψ k a - ψ r a) * c k
  have hT : T a (∑ k ∈ insert j (insert r t), c k • v k) = 0 := by rw [hc, map_zero]
  have hS : ψ r a • ∑ k ∈ insert j (insert r t), c k • v k = 0 := by rw [hc, smul_zero]
  have hdiff : ∑ k ∈ insert j (insert r t), c' k • v k = 0 := by
    have h1 : ∑ k ∈ insert j (insert r t), (ψ k a * c k) • v k = 0 := by
      rw [map_sum] at hT
      refine Eq.trans ?_ hT
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hv_eig k a, smul_smul, mul_comm]
    have h2 : ∑ k ∈ insert j (insert r t), (ψ r a * c k) • v k = 0 := by
      rw [Finset.smul_sum] at hS
      refine Eq.trans ?_ hS
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]
    calc
      ∑ k ∈ insert j (insert r t), c' k • v k
        = ∑ k ∈ insert j (insert r t), ((ψ k a * c k) • v k - (ψ r a * c k) • v k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [c']; rw [sub_mul, sub_smul]
      _ = (∑ k ∈ insert j (insert r t), (ψ k a * c k) • v k) -
          (∑ k ∈ insert j (insert r t), (ψ r a * c k) • v k) :=
          Finset.sum_sub_distrib _ _
      _ = 0 := by rw [h1, h2, sub_self]
  have hnotmem : r ∉ insert j t := by
    simp only [Finset.mem_insert, not_or]; exact ⟨hjr.symm, hr⟩
  rw [Finset.insert_comm j r t, Finset.sum_insert hnotmem] at hdiff
  have hcr : c' r = 0 := by dsimp only [c']; rw [sub_self, zero_mul]
  rw [hcr, zero_smul, zero_add] at hdiff
  exact hdiff

private lemma joint_eigenvector_coeff_eq_zero {K : Type u} {V : Type w} {ι α : Type*}
    [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]
    (T : α → (V →ₗ[K] V)) (ψ : ι → α → K) (v : ι → V)
    (hv_ne : ∀ i, v i ≠ 0) (hv_eig : ∀ i a, T a (v i) = ψ i a • v i)
    (hψ_inj : Function.Injective ψ) {j : ι} (t : Finset ι) (hjt : j ∉ t)
    (c : ι → K) (hc : ∑ k ∈ insert j t, c k • v k = 0) : c j = 0 := by
  induction t using Finset.induction_on generalizing c with
  | empty =>
    rw [show insert j (∅ : Finset ι) = {j} from rfl, Finset.sum_singleton] at hc
    exact (smul_eq_zero.mp hc).resolve_right (hv_ne j)
  | @insert r t hr iht =>
    have hjr : j ≠ r := fun h => hjt (h ▸ Finset.mem_insert_self r t)
    have hjt' : j ∉ t := fun h => hjt (Finset.mem_insert_of_mem h)
    have hex_a : ∃ a : α, ψ j a ≠ ψ r a := by
      by_contra hall; push Not at hall; exact hjr (hψ_inj (funext hall))
    obtain ⟨a, ha⟩ := hex_a
    have hsum' := joint_eigenvector_eliminate_one T ψ v hv_eig hr hjr a c hc
    have hcj' : (ψ j a - ψ r a) * c j = 0 := iht hjt' _ hsum'
    exact (mul_eq_zero.mp hcj').resolve_left (sub_ne_zero.mpr ha)

private lemma linearIndependent_of_joint_eigenvectors {K : Type u} {V : Type w} {ι α : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (T : α → (V →ₗ[K] V)) (ψ : ι → α → K) (v : ι → V)
    (hv_ne : ∀ i, v i ≠ 0) (hv_eig : ∀ i a, T a (v i) = ψ i a • v i)
    (hψ_inj : Function.Injective ψ) :
    LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _ i hi; exact absurd hi (Finset.notMem_empty i)
  | @insert j s hj ih =>
    intro g hsum i hi
    have hgj : g j = 0 := joint_eigenvector_coeff_eq_zero T ψ v hv_ne hv_eig hψ_inj s hj g hsum
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hgj
    · rw [Finset.sum_insert hj, hgj, zero_smul, zero_add] at hsum
      exact ih g hsum i his

private noncomputable def sl2UProj {F : Type v} [Field F] [Fintype F]
    {K : Type u} [Field K] {V : Type w} [AddCommGroup V] [Module K V]
    (ψ : NontrivialAddChar F K)
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V) (y : F) : V →ₗ[K] V :=
  (Fintype.card F : K)⁻¹ • ∑ b : F, ψ.toFun (-(y * b)) • ρ (sl2U b)

private lemma sl2UProj_sum_eq_one {F : Type v} [Field F] [Fintype F]
    {K : Type u} [Field K] {V : Type w} [AddCommGroup V] [Module K V]
    (hcharK : (ringChar F : K) ≠ 0) (ψ : NontrivialAddChar F K)
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V) :
    ∑ y : F, sl2UProj ψ ρ y = 1 := by
  classical
  have hcardK : (Fintype.card F : K) ≠ 0 := card_F_cast_ne_zero hcharK
  ext v
  simp only [sl2UProj, LinearMap.sum_apply, LinearMap.smul_apply, one_apply_eq_self]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ b : F, ∑ y : F, ψ.toFun (-(y * b)) • ρ (sl2U b) v =
      (∑ y : F, ψ.toFun ((-b) * y)) • ρ (sl2U b) v := fun b => by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2; ring
  simp only [hinner, ψ.sum_mul_eq]
  rw [Finset.sum_eq_single (0 : F)]
  · simp only [neg_zero, ↓reduceIte, sl2U_zero, map_one, one_apply_eq_self, smul_smul,
      inv_mul_cancel₀ hcardK, one_smul]
  · intro b _ hb
    have hnb : -b ≠ 0 := neg_ne_zero.mpr hb
    simp only [hnb, ↓reduceIte, zero_smul]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

private lemma sl2UProj_eigenvector {F : Type v} [Field F] [Fintype F]
    {K : Type u} [Field K] {V : Type w} [AddCommGroup V] [Module K V]
    (ψ : NontrivialAddChar F K)
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V) (y c : F) (v : V) :
    ρ (sl2U c) (sl2UProj ψ ρ y v) = ψ.toFun (y * c) • sl2UProj ψ ρ y v := by
  simp only [sl2UProj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  rw [smul_comm]
  congr 1
  calc
    ∑ b : F, ψ.toFun (-(y * b)) • ρ (sl2U c) (ρ (sl2U b) v)
      = ∑ b : F, ψ.toFun (-(y * b)) • ρ (sl2U (c + b)) v := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [sl2U_add, map_mul, mul_apply_eq_comp]
    _ = ∑ d : F, ψ.toFun (-(y * (d - c))) • ρ (sl2U d) v :=
        Fintype.sum_equiv (Equiv.addLeft c) _ _ fun b => by
          change ψ.toFun (-(y * b)) • ρ (sl2U (c + b)) v =
            ψ.toFun (-(y * ((c + b) - c))) • ρ (sl2U (c + b)) v
          rw [add_sub_cancel_left]
    _ = ∑ d : F, ψ.toFun (y * c) • (ψ.toFun (-(y * d)) • ρ (sl2U d) v) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [smul_smul, ← ψ.map_add']
        congr 2; ring
    _ = ψ.toFun (y * c) • ∑ d : F, ψ.toFun (-(y * d)) • ρ (sl2U d) v := Finset.smul_sum.symm

private lemma sl2_u_char_orbit_injective {F : Type v} [Field F] [Fintype F]
    {K : Type u} [Field K] (ψ : NontrivialAddChar F K) {a : Fˣ} {m : ℕ}
    (ha_ord : orderOf a = 2 * m) {y₀ : F} (hy₀ : y₀ ≠ 0) :
    Function.Injective (fun k : Fin m => fun b : F =>
      ψ.toFun (y₀ * (((a⁻¹ : Fˣ) : F) ^ (2 * k.val)) * b)) := by
  intro k₁ k₂ hEq
  by_contra hne
  have hpow_ne : ((a⁻¹ : Fˣ) : F) ^ (2 * k₁.val) ≠ ((a⁻¹ : Fˣ) : F) ^ (2 * k₂.val) := by
    intro hpEq
    have huEq : (a⁻¹ : Fˣ) ^ (2 * k₁.val) = (a⁻¹ : Fˣ) ^ (2 * k₂.val) :=
      Units.ext (by simpa only [Units.val_pow_eq_pow_val] using hpEq)
    have hord_inv : orderOf (a⁻¹ : Fˣ) = 2 * m := by rw [orderOf_inv, ha_ord]
    have hmod : 2 * k₁.val ≡ 2 * k₂.val [MOD 2 * m] := by
      rw [← hord_inv]; exact pow_eq_pow_iff_modEq.mp huEq
    have hlt1 : 2 * k₁.val < 2 * m := by have := k₁.isLt; omega
    have hlt2 : 2 * k₂.val < 2 * m := by have := k₂.isLt; omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact hne (Fin.ext (by omega))
  let c : F := y₀ * (((a⁻¹ : Fˣ) : F) ^ (2 * k₁.val) - ((a⁻¹ : Fˣ) : F) ^ (2 * k₂.val))
  have hc_ne : c ≠ 0 := mul_ne_zero hy₀ (sub_ne_zero.mpr hpow_ne)
  obtain ⟨x₁, hx₁⟩ := ψ.exists_ne_one'
  have hval := congrFun hEq (c⁻¹ * x₁)
  dsimp only at hval
  have hmul1 : ψ.toFun (y₀ * (((a⁻¹ : Fˣ) : F) ^ (2 * k₁.val)) * (c⁻¹ * x₁)) *
      ψ.toFun (-(y₀ * (((a⁻¹ : Fˣ) : F) ^ (2 * k₂.val)) * (c⁻¹ * x₁))) = 1 := by
    rw [hval, ← ψ.map_add', add_neg_cancel, ψ.map_zero']
  rw [← ψ.map_add'] at hmul1
  have harg : y₀ * (((a⁻¹ : Fˣ) : F) ^ (2 * k₁.val)) * (c⁻¹ * x₁) +
      -(y₀ * (((a⁻¹ : Fˣ) : F) ^ (2 * k₂.val)) * (c⁻¹ * x₁)) = x₁ := by
    calc
      _ = (c * c⁻¹) * x₁ := by dsimp only [c]; ring
      _ = x₁ := by rw [mul_inv_cancel₀ hc_ne, one_mul]
  rw [harg] at hmul1
  exact hx₁ hmul1

private lemma sl2_exists_cyclic_u_eigenvectors {F : Type v} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] [IsAlgClosed K]
    (hcharK : (ringChar F : K) ≠ 0) {V : Type w} [AddCommGroup V] [Module K V]
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V) (hnt : ∃ g, ρ g ≠ 1) :
    ∃ (a : Fˣ) (ψ : NontrivialAddChar F K) (y₀ : F) (v₀ : V),
      orderOf a = Fintype.card F - 1 ∧
      y₀ ≠ 0 ∧ v₀ ≠ 0 ∧
      (∀ b : F, ρ (sl2U b) v₀ = ψ.toFun (y₀ * b) • v₀) ∧
      LinearIndependent K (fun k : Fin ((Fintype.card F - 1) / 2) =>
        ρ (sl2D a ^ k.val) v₀) := by
  classical
  obtain ⟨ψ⟩ := exists_nontrivialAddChar F K hcharK
  have hP_sum := sl2UProj_sum_eq_one hcharK ψ ρ
  have hP_eig := sl2UProj_eigenvector ψ ρ
  have hex : ∃ (y₀ : F) (v : V), y₀ ≠ 0 ∧ sl2UProj ψ ρ y₀ v ≠ 0 := by
    by_contra hall
    push Not at hall
    have hP0 : sl2UProj ψ ρ 0 = 1 := by
      rw [← hP_sum, Finset.sum_eq_single (0 : F)]
      · intro y _ hy; ext v; exact hall y v hy
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    obtain ⟨b₀, hb₀⟩ := sl2_nontrivial_on_sl2U ρ hnt
    apply hb₀
    ext v
    have h1 := hP_eig 0 b₀ v
    rw [hP0, one_apply_eq_self, zero_mul, ψ.map_zero', one_smul] at h1
    exact h1
  obtain ⟨y₀, v_raw, hy₀_ne, hv₀_ne⟩ := hex
  let v₀ : V := sl2UProj ψ ρ y₀ v_raw
  obtain ⟨a, ha_gen⟩ := IsCyclic.exists_generator (α := Fˣ)
  have ha_ord : orderOf a = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha_gen, Nat.card_eq_fintype_card, Fintype.card_units]
  let m := (Fintype.card F - 1) / 2
  have hcard_odd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have h2m : 2 * m = Fintype.card F - 1 := by dsimp only [m]; omega
  let vec : Fin m → V := fun k => ρ (sl2D a ^ k.val) v₀
  let χs : Fin m → F → K := fun k b => ψ.toFun (y₀ * (((a⁻¹ : Fˣ) : F) ^ (2 * k.val)) * b)
  have hvec_ne : ∀ k : Fin m, vec k ≠ 0 := fun k h0 => hv₀_ne <| by
    have h1 := congrArg (ρ ((sl2D a ^ k.val)⁻¹)) h0
    rw [map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h1
    exact h1
  have hvec_eig : ∀ (k : Fin m) (b : F), ρ (sl2U b) (vec k) = χs k b • vec k := fun k b => by
    dsimp only [vec, χs]
    rw [← mul_apply_eq_comp, ← map_mul, sl2U_mul_sl2D_pow, map_mul, mul_apply_eq_comp,
      hP_eig, map_smul, mul_assoc]
  have hχ_inj : Function.Injective χs :=
    sl2_u_char_orbit_injective ψ (ha_ord.trans h2m.symm) hy₀_ne
  exact ⟨a, ψ, y₀, v₀, ha_ord, hy₀_ne, hv₀_ne, fun b => hP_eig y₀ b v_raw,
    linearIndependent_of_joint_eigenvectors (fun b => ρ (sl2U b)) χs vec hvec_ne hvec_eig hχ_inj⟩

/-- **Cross-Characteristic Frobenius Lower Bound for `SL₂(F)`:** over every finite field `F` of
odd characteristic (`ringChar F ≠ 2`) and every algebraically closed field `K` with
`(ringChar F : K) ≠ 0`, every nontrivial finite-dimensional `K`-representation of `SL₂(F)` has
dimension at least `(Fintype.card F - 1) / 2`. -/
theorem sl2_nontrivial_finrank_ge {F : Type v} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] [IsAlgClosed K]
    (hcharK : (ringChar F : K) ≠ 0) {V : Type w} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V) (hnt : ∃ g, ρ g ≠ 1) :
    (Fintype.card F - 1) / 2 ≤ Module.finrank K V := by
  obtain ⟨_, _, _, _, _, _, _, _, hli⟩ := sl2_exists_cyclic_u_eigenvectors hF hcharK ρ hnt
  simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank

private lemma toMatrix_cyclic_shift {K : Type u} {V : Type w} [Field K]
    [AddCommGroup V] [Module K V] {m : ℕ} (hm : 0 < m)
    (b : Module.Basis (Fin m) K V) (T : V →ₗ[K] V) (c : K)
    (hstep : ∀ k : Fin m, T (b k) =
      if h : k.val + 1 < m then b ⟨k.val + 1, h⟩ else c • b ⟨0, hm⟩) (i j : Fin m) :
    LinearMap.toMatrix b b T i j =
      if i = finRotate m j then (if j.val + 1 = m then c else 1) else 0 := by
  rw [LinearMap.toMatrix_apply, hstep j]
  by_cases hlt : j.val + 1 < m
  · have hne : j.val + 1 ≠ m := by omega
    have hrot : finRotate m j = ⟨j.val + 1, hlt⟩ := by
      cases m with
      | zero => omega
      | succ n =>
        have hne_last : j ≠ Fin.last n := fun h => by rw [h, Fin.val_last] at hlt; omega
        ext; exact coe_finRotate_of_ne_last hne_last
    simp only [hlt, ↓reduceDIte, hne, ↓reduceIte, hrot, b.repr_self, Finsupp.single_apply, eq_comm]
  · have heq : j.val + 1 = m := by have := j.isLt; omega
    have hrot : finRotate m j = ⟨0, hm⟩ := by
      cases m with
      | zero => omega
      | succ n =>
        have hlast : j = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
        rw [hlast, finRotate_last]; rfl
    simp only [hlt, ↓reduceDIte]
    simp only [heq, ↓reduceIte, hrot, map_smul, b.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    by_cases hi : i = ⟨0, hm⟩
    · subst hi; simp only [↓reduceIte, mul_one]
    · simp only [hi, Ne.symm hi, ↓reduceIte, mul_zero]

private lemma linearMap_det_cyclic_shift {K : Type u} {V : Type w} [Field K]
    [AddCommGroup V] [Module K V] {m : ℕ} (hm : 0 < m)
    (b : Module.Basis (Fin m) K V) (T : V →ₗ[K] V) (c : K)
    (hstep : ∀ k : Fin m, T (b k) =
      if h : k.val + 1 < m then b ⟨k.val + 1, h⟩ else c • b ⟨0, hm⟩) :
    LinearMap.det T = (-1 : K) ^ (m - 1) * c := by
  have hdet_eq : LinearMap.det T = (LinearMap.toMatrix b b T).det :=
    (LinearMap.det_toMatrix b T).symm
  have hM := toMatrix_cyclic_shift hm b T c hstep
  rw [hdet_eq, Matrix.det_apply, Finset.sum_eq_single (finRotate m)]
  · let lastIdx : Fin m := ⟨m - 1, by omega⟩
    have hlast_eq : lastIdx.val + 1 = m := by dsimp only [lastIdx]; omega
    have hprod : ∏ j : Fin m, LinearMap.toMatrix b b T (finRotate m j) j = c := by
      have hpt : ∀ j : Fin m, LinearMap.toMatrix b b T (finRotate m j) j =
          if j = lastIdx then c else 1 := fun j => by
        rw [hM (finRotate m j) j]; simp only [↓reduceIte]
        by_cases hj : j = lastIdx
        · subst hj; simp only [hlast_eq, ↓reduceIte]
        · have hne : j.val + 1 ≠ m := fun heq => hj (Fin.ext (by dsimp only [lastIdx]; omega))
          simp only [hj, hne, ↓reduceIte]
      simp only [hpt]
      rw [Finset.prod_eq_single lastIdx]
      · simp only [↓reduceIte]
      · intro j _ hj; simp only [hj, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod, sign_finRotate, Units.smul_def, zsmul_eq_mul]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
  · intro σ _ hσ
    have hex : ∃ j : Fin m, σ j ≠ finRotate m j := by
      by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    obtain ⟨j, hj⟩ := hex
    have hprod0 : ∏ i : Fin m, LinearMap.toMatrix b b T (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hM (σ j) j]; simp only [hj, ↓reduceIte])
    rw [hprod0, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma det_rep_eq_one_of_mem_commutator {G : Type v} [Group G]
    {K : Type u} [Field K] {V : Type w} [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) {g : G} (hg : g ∈ commutator G) :
    LinearMap.det (ρ g) = 1 := by
  let detHom : G →* Kˣ :=
    { toFun := fun x =>
        Units.mk0 (LinearMap.det (ρ x)) (by
          intro h0
          have hmul : LinearMap.det (ρ x) * LinearMap.det (ρ x⁻¹) = 1 := by
            rw [← LinearMap.det_comp, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel,
              map_one]
            exact LinearMap.det_id
          rw [h0, zero_mul] at hmul
          exact zero_ne_one hmul)
      map_one' := Units.ext (by
        rw [Units.val_mk0, map_one, Units.val_one]
        exact LinearMap.det_id)
      map_mul' := fun x y => Units.ext (by
        simp only [Units.val_mk0, map_mul, Module.End.mul_eq_comp, LinearMap.det_comp,
          Units.val_mul]) }
  have hker : commutator G ≤ detHom.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def,
      map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (detHom x) (detHom y),
      mul_assoc (detHom y), mul_inv_cancel, mul_one, mul_inv_cancel]
  exact congrArg Units.val (MonoidHom.mem_ker.mp (hker hg))

private lemma unit_gen_half_pow_eq_neg_one {F : Type v} [Field F] {a : Fˣ} {m : ℕ}
    (hm_pos : 0 < m) (ha_ord : orderOf a = 2 * m) : a ^ m = -1 := by
  have hsq : (a ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← ha_ord, pow_orderOf_eq_one]
  have hne1 : a ^ m ≠ 1 := fun h1 => by
    have hle := Nat.le_of_dvd hm_pos (orderOf_dvd_of_pow_eq_one h1)
    omega
  have hval : ((a ^ m : Fˣ) : F) ^ 2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hsq
  rcases sq_eq_one_iff.mp hval with h1 | hm1
  · exact absurd (Units.ext h1) hne1
  · exact Units.ext hm1

private lemma basis_repr_diag_apply {K : Type u} {V : Type w} [Field K]
    [AddCommGroup V] [Module K V] {m : ℕ} (b : Module.Basis (Fin m) K V)
    (T : V →ₗ[K] V) (μ : Fin m → K) (hTeig : ∀ j : Fin m, T (b j) = μ j • b j)
    (v : V) (k : Fin m) : b.repr (T v) k = μ k * b.repr v k := by
  conv_lhs => rw [← b.sum_repr v]
  rw [map_sum, map_sum]
  change (Finsupp.applyAddHom (M := K) k) (∑ j : Fin m, b.repr (T (b.repr v j • b j))) = _
  rw [map_sum]
  have hterm : ∀ j : Fin m,
      b.repr (T (b.repr v j • b j)) k = if j = k then μ k * b.repr v k else 0 := fun j => by
    rw [map_smul, hTeig j, smul_smul, map_smul, b.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, mul_one]; ring
    · simp only [hjk, ↓reduceIte, mul_zero]
  rw [Finset.sum_eq_single k]
  · change b.repr (T (b.repr v k • b k)) k = _; rw [hterm k]; simp only [↓reduceIte]
  · intro j _ hjk
    change b.repr (T (b.repr v j • b j)) k = 0; rw [hterm j]; simp only [hjk, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma sl2_neg_one_eigenvector_on_cyclic_basis {F : Type v} [Field F] [Fintype F]
    {K : Type u} [Field K] {V : Type w} [AddCommGroup V] [Module K V]
    {ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V}
    {m : ℕ} (hm_pos : 0 < m) {a : Fˣ} (ha_ord : orderOf a = 2 * m)
    (ψ : NontrivialAddChar F K) {y₀ : F} (hy₀ : y₀ ≠ 0) {v₀ : V}
    (hv₀_eig : ∀ b' : F, ρ (sl2U b') v₀ = ψ.toFun (y₀ * b') • v₀)
    (b : Module.Basis (Fin m) K V) (hb_apply : ∀ k : Fin m, b k = ρ (sl2D a ^ k.val) v₀) :
    ρ (-1) v₀ = b.repr (ρ (-1) v₀) ⟨0, hm_pos⟩ • v₀ := by
  have hzero_other : ∀ k : Fin m, k ≠ ⟨0, hm_pos⟩ → b.repr (ρ (-1) v₀) k = 0 := by
    intro k hk
    by_contra hck
    have hne_pow : ((a⁻¹ : Fˣ) : F) ^ (2 * k.val) ≠ 1 := fun h1 => by
      have hu1 : (a⁻¹ : Fˣ) ^ (2 * k.val) = 1 :=
        Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h1)
      have hdvd : orderOf (a⁻¹ : Fˣ) ∣ 2 * k.val := orderOf_dvd_of_pow_eq_one hu1
      rw [orderOf_inv, ha_ord] at hdvd
      have hpos : 0 < 2 * k.val := by
        have : k.val ≠ 0 := fun h0 => hk (Fin.ext h0); omega
      have hle := Nat.le_of_dvd hpos hdvd
      have := k.isLt; omega
    let dF : F := y₀ * (1 - ((a⁻¹ : Fˣ) : F) ^ (2 * k.val))
    have hdF_ne : dF ≠ 0 := mul_ne_zero hy₀ (sub_ne_zero.mpr hne_pow.symm)
    obtain ⟨x₁, hx₁⟩ := ψ.exists_ne_one'
    let b' : F := dF⁻¹ * x₁
    have hcomm_neg : sl2U b' * (-1 : Matrix.SpecialLinearGroup (Fin 2) F) =
        (-1 : Matrix.SpecialLinearGroup (Fin 2) F) * sl2U b' := by
      rw [mul_neg, mul_one, neg_mul, one_mul]
    have hrepr_lhs : b.repr (ρ (sl2U b') (ρ (-1) v₀)) k =
        ψ.toFun (y₀ * b') * b.repr (ρ (-1) v₀) k := by
      have heig_neg : ρ (sl2U b') (ρ (-1) v₀) = ψ.toFun (y₀ * b') • ρ (-1) v₀ := by
        rw [← mul_apply_eq_comp, ← map_mul, hcomm_neg, map_mul, mul_apply_eq_comp,
          hv₀_eig, map_smul]
      rw [heig_neg, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hrepr_rhs : b.repr (ρ (sl2U b') (ρ (-1) v₀)) k =
        ψ.toFun (y₀ * (((a⁻¹ : Fˣ) : F) ^ (2 * k.val)) * b') * b.repr (ρ (-1) v₀) k :=
      basis_repr_diag_apply b (ρ (sl2U b'))
        (fun j => ψ.toFun (y₀ * (((a⁻¹ : Fˣ) : F) ^ (2 * j.val)) * b'))
        (fun j => by
          rw [hb_apply j, ← mul_apply_eq_comp, ← map_mul, sl2U_mul_sl2D_pow, map_mul,
            mul_apply_eq_comp, hv₀_eig, map_smul, mul_assoc])
        (ρ (-1) v₀) k
    have hψeq : ψ.toFun (y₀ * b') =
        ψ.toFun (y₀ * (((a⁻¹ : Fˣ) : F) ^ (2 * k.val)) * b') :=
      mul_right_cancel₀ hck (hrepr_lhs.symm.trans hrepr_rhs)
    have hmul1 : ψ.toFun (y₀ * b') *
        ψ.toFun (-(y₀ * (((a⁻¹ : Fˣ) : F) ^ (2 * k.val)) * b')) = 1 := by
      rw [hψeq, ← ψ.map_add', add_neg_cancel, ψ.map_zero']
    rw [← ψ.map_add'] at hmul1
    have harg : y₀ * b' + -(y₀ * (((a⁻¹ : Fˣ) : F) ^ (2 * k.val)) * b') = x₁ := by
      calc _ = (dF * dF⁻¹) * x₁ := by dsimp only [dF, b']; ring
        _ = x₁ := by rw [mul_inv_cancel₀ hdF_ne, one_mul]
    rw [harg] at hmul1; exact hx₁ hmul1
  conv_lhs => rw [← b.sum_repr (ρ (-1) v₀)]
  rw [Finset.sum_eq_single ⟨0, hm_pos⟩]
  · rw [hb_apply ⟨0, hm_pos⟩, pow_zero, map_one, one_apply_eq_self]
  · intro k _ hk; rw [hzero_other k hk, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Minimal-Dimension Central Sign Rigidity for `SL₂(F)`:** if a nontrivial `K`-representation
`ρ` of `SL₂(F)` (`ringChar F ≠ 2`, `(ringChar F : K) ≠ 0`) achieves the minimum dimension
`(q - 1) / 2`, then the central involution `-1` acts as the exact scalar
`(-1) ^ ((q - 1) / 2 - 1) • 1` (`+1` when `q % 4 = 3`, `-1` when `q % 4 = 1`). -/
theorem sl2_neg_one_of_finrank_eq_half_sub_one {F : Type v} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] [IsAlgClosed K]
    (hcharK : (ringChar F : K) ≠ 0) {V : Type w} [AddCommGroup V] [Module K V]
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V) (hnt : ∃ g, ρ g ≠ 1)
    (hdim : Module.finrank K V = (Fintype.card F - 1) / 2) :
    ρ (-1) = ((-1 : K) ^ ((Fintype.card F - 1) / 2 - 1)) • (1 : Module.End K V) := by
  let m := (Fintype.card F - 1) / 2
  have hge3 : 3 ≤ Fintype.card F := card_ge_three_of_ringChar_ne_two F hF
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have h2m : 2 * m = Fintype.card F - 1 := by dsimp only [m]; omega
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  obtain ⟨a, ψ, y₀, v₀, ha_ord, hy₀, _, hv₀_eig, hli⟩ :=
    sl2_exists_cyclic_u_eigenvectors hF hcharK ρ hnt
  let b : Module.Basis (Fin m) K V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
  have hb_apply : ∀ k : Fin m, b k = ρ (sl2D a ^ k.val) v₀ := fun k => by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have ham : a ^ m = -1 := unit_gen_half_pow_eq_neg_one hm_pos (ha_ord.trans h2m.symm)
  have hDm : sl2D a ^ m = -1 := by rw [sl2D_pow, ham, sl2D_neg_one]
  let c : K := b.repr (ρ (-1) v₀) ⟨0, hm_pos⟩
  have hneg_v₀ : ρ (-1) v₀ = c • v₀ :=
    sl2_neg_one_eigenvector_on_cyclic_basis hm_pos (ha_ord.trans h2m.symm) ψ hy₀ hv₀_eig b hb_apply
  have hneg_eq : ρ (-1) = c • (1 : Module.End K V) := by
    apply b.ext; intro k
    rw [hb_apply k, LinearMap.smul_apply, one_apply_eq_self, ← mul_apply_eq_comp, ← map_mul,
      neg_mul, one_mul,
      show -(sl2D a ^ k.val) = sl2D a ^ k.val * (-1) by rw [mul_neg, mul_one],
      map_mul, mul_apply_eq_comp, hneg_v₀, map_smul]
  have hstep : ∀ k : Fin m, ρ (sl2D a) (b k) =
      if h : k.val + 1 < m then b ⟨k.val + 1, h⟩ else c • b ⟨0, hm_pos⟩ := fun k => by
    rw [hb_apply k, ← mul_apply_eq_comp, ← map_mul, ← pow_succ']
    by_cases hlt : k.val + 1 < m
    · simp only [hlt, ↓reduceDIte, hb_apply]
    · have heq : k.val + 1 = m := by have := k.isLt; omega
      simp only [hlt, ↓reduceDIte]
      simp only [heq, hDm, hneg_v₀, hb_apply, pow_zero, map_one, one_apply_eq_self]
  have hdet_shift : LinearMap.det (ρ (sl2D a)) = (-1 : K) ^ (m - 1) * c :=
    linearMap_det_cyclic_shift hm_pos b (ρ (sl2D a)) c hstep
  have hDa_comm : sl2D a ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) F) := by
    by_cases h4 : 4 ≤ Fintype.card F
    · obtain ⟨_, _, _, hperf_iff, _⟩ :=
        Cslib.GroupTheory.HallAndPSL2.psl2_and_sl2_finite_field_dichotomy F
      rw [hperf_iff.mpr h4]; exact Subgroup.mem_top _
    · have h3 : Fintype.card F = 3 := by omega
      have hm1 : m = 1 := by dsimp only [m]; omega
      have ha_neg : a = -1 := by simpa only [hm1, pow_one] using ham
      rw [ha_neg, sl2D_neg_one]; exact sl2_neg_one_mem_commutator_of_card_three h3
  have hdet1 : LinearMap.det (ρ (sl2D a)) = 1 := det_rep_eq_one_of_mem_commutator ρ hDa_comm
  have hc_eq : c = (-1 : K) ^ (m - 1) := by
    have hmul : (-1 : K) ^ (m - 1) * c = 1 := hdet_shift.symm.trans hdet1
    calc c = ((-1 : K) ^ (m - 1) * (-1 : K) ^ (m - 1)) * c := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      _ = (-1 : K) ^ (m - 1) * ((-1 : K) ^ (m - 1) * c) := by ring
      _ = (-1 : K) ^ (m - 1) := by rw [hmul, mul_one]
  rw [hneg_eq, hc_eq]

/-- **Faithful / Odd-Central Lower Bound for `q ≡ 3 (mod 4)`:** for every finite field `F` with
`Fintype.card F % 4 = 3` and every algebraically closed field `K` with `(ringChar F : K) ≠ 0`,
every finite-dimensional `K`-representation `ρ` of `SL₂(F)` with `ρ (-1) ≠ 1` (in particular,
every faithful representation) has dimension at least `(Fintype.card F + 1) / 2`. -/
theorem sl2_odd_central_finrank_ge_half_add_one {F : Type v} [Field F] [Fintype F]
    (h3 : Fintype.card F % 4 = 3) {K : Type u} [Field K] [IsAlgClosed K]
    (hcharK : (ringChar F : K) ≠ 0) {V : Type w} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V) (hneg : ρ (-1) ≠ 1) :
    (Fintype.card F + 1) / 2 ≤ Module.finrank K V := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four (by omega)
  have hge := sl2_nontrivial_finrank_ge hF hcharK ρ ⟨-1, hneg⟩
  by_contra hlt
  have hdim : Module.finrank K V = (Fintype.card F - 1) / 2 := by omega
  have hsign := sl2_neg_one_of_finrank_eq_half_sub_one hF hcharK ρ ⟨-1, hneg⟩ hdim
  have heven : Even ((Fintype.card F - 1) / 2 - 1) := ⟨(Fintype.card F - 3) / 4, by omega⟩
  rw [heven.neg_one_pow, one_smul] at hsign
  exact hneg hsign

/-- **Projective / Even-Central Lower Bound for `q ≡ 1 (mod 4)`:** for every finite field `F` with
`Fintype.card F % 4 = 1` and every algebraically closed field `K` with `(2 : K) ≠ 0` and
`(ringChar F : K) ≠ 0`, every nontrivial finite-dimensional `K`-representation `ρ` of `SL₂(F)`
with `ρ (-1) = 1` (factoring through `PSL₂(F)`) has dimension at least `(Fintype.card F + 1) / 2`.
-/
theorem sl2_even_central_nontrivial_finrank_ge_half_add_one {F : Type v} [Field F] [Fintype F]
    (h1 : Fintype.card F % 4 = 1) {K : Type u} [Field K] [IsAlgClosed K]
    (h2K : (2 : K) ≠ 0) (hcharK : (ringChar F : K) ≠ 0)
    {V : Type w} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V)
    (hnt : ∃ g, ρ g ≠ 1) (heven_cent : ρ (-1) = 1) :
    (Fintype.card F + 1) / 2 ≤ Module.finrank K V := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four (by omega)
  have hge := sl2_nontrivial_finrank_ge hF hcharK ρ hnt
  by_contra hlt
  have hdim : Module.finrank K V = (Fintype.card F - 1) / 2 := by omega
  have hsign := sl2_neg_one_of_finrank_eq_half_sub_one hF hcharK ρ hnt hdim
  have hge3 : 3 ≤ Fintype.card F := card_ge_three_of_ringChar_ne_two F hF
  have hodd : Odd ((Fintype.card F - 1) / 2 - 1) := ⟨(Fintype.card F - 5) / 4, by omega⟩
  rw [hodd.neg_one_pow, neg_smul, one_smul] at hsign
  have h1m1 : (1 : Module.End K V) = -1 := heven_cent.symm.trans hsign
  have hpos : 0 < Module.finrank K V := by omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hv_eq := LinearMap.congr_fun h1m1 v
  simp only [one_apply_eq_self, LinearMap.neg_apply] at hv_eq
  have h2v : (2 : K) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hv_eq
  exact hv ((smul_eq_zero.mp h2v).resolve_left h2K)

end FrobeniusLowerBound

/-! ### Part 3. Quadratic Gauss Sums and the Finite-Field Weil Representation -/

section WeilRepresentation

private def chiK (F : Type v) [Field F] [Fintype F] [DecidableEq F]
    (K : Type u) [Field K] (x : F) : K :=
  (quadraticChar F x : K)

private lemma chiK_mul {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    {K : Type u} [Field K] (x y : F) :
    chiK F K (x * y) = chiK F K x * chiK F K y := by
  simp only [chiK, map_mul, Int.cast_mul]

private lemma chiK_one {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    {K : Type u} [Field K] : chiK F K 1 = 1 := by
  simp only [chiK, map_one, Int.cast_one]

private lemma chiK_sq_eq_one {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    {K : Type u} [Field K] {x : F} (hx : x ≠ 0) : chiK F K x ^ 2 = 1 := by
  simp only [chiK, ← Int.cast_pow, quadraticChar_sq_one hx, Int.cast_one]

private lemma chiK_inv {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    {K : Type u} [Field K] {x : F} (hx : x ≠ 0) : chiK F K x⁻¹ = chiK F K x := by
  have hsq : chiK F K x * chiK F K x = 1 := by simpa only [sq] using chiK_sq_eq_one (K := K) hx
  have hmul : chiK F K x⁻¹ * chiK F K x = 1 := by
    rw [← chiK_mul, inv_mul_cancel₀ hx, chiK_one]
  calc
    chiK F K x⁻¹ = (chiK F K x⁻¹ * chiK F K x) * chiK F K x := by
      rw [mul_assoc, hsq, mul_one]
    _ = chiK F K x := by rw [hmul, one_mul]

private lemma chiK_neg_one_eq {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (K : Type u) [Field K] :
    chiK F K (-1) = if Fintype.card F % 4 = 3 then -1 else 1 := by
  dsimp only [chiK]
  by_cases h3 : Fintype.card F % 4 = 3
  · have hnsq : ¬ IsSquare (-1 : F) := by
      rw [FiniteField.isSquare_neg_one_iff]; exact not_not.mpr h3
    simp only [h3, ↓reduceIte, quadraticChar_neg_one_iff_not_isSquare.mpr hnsq, Int.cast_neg,
      Int.cast_one]
  · have hsq : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr h3
    have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    simp only [h3, ↓reduceIte, (quadraticChar_one_iff_isSquare hm1).mpr hsq, Int.cast_one]

private def gaussSum {F : Type v} [Field F] [Fintype F] {K : Type u} [Field K]
    (ψ : NontrivialAddChar F K) : K :=
  ∑ x : F, ψ.toFun (x ^ 2)

private lemma gaussSum_eq_chi_sum {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (ψ : NontrivialAddChar F K) :
    gaussSum ψ = ∑ a : F, chiK F K a * ψ.toFun a := by
  have hsum0 : ∑ a : F, ψ.toFun a = 0 := by
    have h := ψ.sum_mul_eq (1 : F)
    simp only [one_mul, one_ne_zero, ↓reduceIte] at h
    exact h
  calc
    gaussSum ψ = ∑ a : F, ∑ x ∈ Finset.univ.filter (fun x : F => x ^ 2 = a), ψ.toFun (x ^ 2) :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    _ = ∑ a : F, (#(Finset.univ.filter (fun x : F => x ^ 2 = a)) : K) * ψ.toFun a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hconst : ∑ x ∈ Finset.univ.filter (fun x : F => x ^ 2 = a), ψ.toFun (x ^ 2) =
            ∑ _x ∈ Finset.univ.filter (fun x : F => x ^ 2 = a), ψ.toFun a :=
          Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).right]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ a : F, (chiK F K a + 1) * ψ.toFun a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        have hcardZ := quadraticChar_card_sqrts hF a
        have hfilter : Finset.univ.filter (fun x : F => x ^ 2 = a) =
            {x : F | x ^ 2 = a}.toFinset := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
            Set.mem_ofPred_eq]
        rw [hfilter]
        have hcast := congrArg (Int.cast (R := K)) hcardZ
        simpa only [chiK, Int.cast_natCast, Int.cast_add, Int.cast_one] using hcast
    _ = (∑ a : F, chiK F K a * ψ.toFun a) + ∑ a : F, ψ.toFun a := by
        simp only [add_mul, one_mul, Finset.sum_add_distrib]
    _ = ∑ a : F, chiK F K a * ψ.toFun a := by rw [hsum0, add_zero]

private lemma gaussSum_sq {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (ψ : NontrivialAddChar F K) :
    gaussSum ψ ^ 2 = chiK F K (-1) * (Fintype.card F : K) := by
  rw [sq, gaussSum_eq_chi_sum hF, Finset.sum_mul]
  have h1 : ∑ x : F, chiK F K x * ψ.toFun x * ∑ y : F, chiK F K y * ψ.toFun y =
      ∑ x ∈ Finset.univ.erase (0 : F), ∑ t : F, chiK F K t * ψ.toFun ((1 + t) * x) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    have h0 : chiK F K 0 = 0 := by simp only [chiK, MulChar.map_zero, Int.cast_zero]
    rw [h0, zero_mul, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_ne : x ≠ 0 := Finset.ne_of_mem_erase hx
    rw [Finset.mul_sum]
    calc
      ∑ y : F, chiK F K x * ψ.toFun x * (chiK F K y * ψ.toFun y)
        = ∑ t : F, chiK F K x * ψ.toFun x * (chiK F K (x * t) * ψ.toFun (x * t)) :=
          (Fintype.sum_equiv (Equiv.mulLeft₀ x hx_ne) _ _ (fun _ => rfl)).symm
      _ = ∑ t : F, chiK F K t * ψ.toFun ((1 + t) * x) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [chiK_mul, show chiK F K x * ψ.toFun x * (chiK F K x * chiK F K t * ψ.toFun (x * t)) =
            (chiK F K x ^ 2) * chiK F K t * (ψ.toFun x * ψ.toFun (x * t)) by ring,
            chiK_sq_eq_one hx_ne, one_mul, ← ψ.map_add']
          congr 2; ring
  rw [h1, Finset.sum_comm]
  have hinner : ∀ t : F, ∑ x ∈ Finset.univ.erase (0 : F), chiK F K t * ψ.toFun ((1 + t) * x) =
      chiK F K t * ((if 1 + t = 0 then (Fintype.card F : K) else 0) - 1) := by
    intro t
    rw [← Finset.mul_sum]
    congr 1
    have hfull := ψ.sum_mul_eq (1 + t)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), mul_zero, ψ.map_zero'] at hfull
    linear_combination hfull
  simp only [hinner]
  have hchi_sum : ∑ t : F, chiK F K t = 0 := by
    simpa only [chiK, ← Int.cast_sum, Int.cast_zero] using
      congrArg (Int.cast (R := K)) (quadraticChar_sum_zero hF)
  calc
    ∑ t : F, chiK F K t * ((if 1 + t = 0 then (Fintype.card F : K) else 0) - 1)
      = (∑ t : F, chiK F K t * (if 1 + t = 0 then (Fintype.card F : K) else 0)) -
        ∑ t : F, chiK F K t := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    _ = chiK F K (-1) * (Fintype.card F : K) := by
        rw [hchi_sum, sub_zero, Finset.sum_eq_single (-1 : F)]
        · simp only [add_neg_cancel, ↓reduceIte]
        · intro t _ ht
          have hne : 1 + t ≠ 0 := fun h => ht (eq_neg_of_add_eq_zero_right h)
          simp only [hne, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h

private lemma gaussSum_ne_zero {F : Type v} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (hcharK : (ringChar F : K) ≠ 0)
    (ψ : NontrivialAddChar F K) : gaussSum ψ ≠ 0 := by
  classical
  intro h0
  have hsq := gaussSum_sq hF ψ
  rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
  have hchi_ne : chiK F K (-1) ≠ 0 := by
    intro hc0
    have h1 := chiK_sq_eq_one (F := F) (K := K) (neg_ne_zero.mpr one_ne_zero)
    rw [hc0, zero_pow (by decide : 2 ≠ 0)] at h1
    exact zero_ne_one h1
  exact mul_ne_zero hchi_ne (card_F_cast_ne_zero hcharK) hsq.symm

private lemma gaussSum_quad {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (ψ : NontrivialAddChar F K)
    {u : F} (hu : u ≠ 0) (w : F) :
    ∑ y : F, ψ.toFun (u * y ^ 2 - 2 * w * y) =
      ψ.toFun (-(w ^ 2 / u)) * chiK F K u * gaussSum ψ := by
  have hshift : ∑ y : F, ψ.toFun (u * y ^ 2 - 2 * w * y) =
      ψ.toFun (-(w ^ 2 / u)) * ∑ t : F, ψ.toFun (u * t ^ 2) := by
    rw [Finset.mul_sum]
    calc
      ∑ y : F, ψ.toFun (u * y ^ 2 - 2 * w * y)
        = ∑ t : F, ψ.toFun (u * (t + w / u) ^ 2 - 2 * w * (t + w / u)) :=
          (Fintype.sum_equiv (Equiv.addRight (w / u)) _ _ (fun _ => rfl)).symm
      _ = ∑ t : F, ψ.toFun (-(w ^ 2 / u)) * ψ.toFun (u * t ^ 2) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← ψ.map_add']
          congr 1
          field_simp [hu]; ring
  rw [hshift, mul_assoc]
  congr 1
  let ψu : NontrivialAddChar F K :=
    { toFun := fun x => ψ.toFun (u * x)
      map_zero' := by rw [mul_zero, ψ.map_zero']
      map_add' := fun x y => by rw [mul_add, ψ.map_add']
      exists_ne_one' := by
        obtain ⟨x₁, hx₁⟩ := ψ.exists_ne_one'
        exact ⟨u⁻¹ * x₁, by rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]; exact hx₁⟩ }
  change gaussSum ψu = chiK F K u * gaussSum ψ
  rw [gaussSum_eq_chi_sum hF ψu, gaussSum_eq_chi_sum hF ψ, Finset.mul_sum]
  calc
    ∑ a : F, chiK F K a * ψ.toFun (u * a)
      = ∑ b : F, chiK F K (u⁻¹ * b) * ψ.toFun b :=
        Fintype.sum_equiv (Equiv.mulLeft₀ u hu) _ _ fun a => by
          simp only [Equiv.mulLeft₀_apply, inv_mul_cancel_left₀ hu]
    _ = ∑ b : F, chiK F K u * (chiK F K b * ψ.toFun b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [chiK_mul, chiK_inv hu, mul_assoc]

private def weilMap {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    {K : Type u} [Field K] (ψ : NontrivialAddChar F K)
    (g : Matrix.SpecialLinearGroup (Fin 2) F) : (F → K) →ₗ[K] (F → K) where
  toFun f x :=
    let a := g.val 0 0
    let b := g.val 0 1
    let c := g.val 1 0
    let d := g.val 1 1
    if c = 0 then
      chiK F K a * ψ.toFun (a * b * x ^ 2) * f (a * x)
    else
      chiK F K c * (gaussSum ψ)⁻¹ *
        ∑ y : F, ψ.toFun ((a * x ^ 2 - 2 * x * y + d * y ^ 2) / c) * f y
  map_add' f₁ f₂ := by
    ext x
    dsimp only [Pi.add_apply]
    split_ifs
    · ring
    · simp only [mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    ext x
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · ring
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring

private lemma weilMap_one {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    {K : Type u} [Field K] (ψ : NontrivialAddChar F K) :
    weilMap ψ 1 = 1 := by
  refine LinearMap.ext fun f => funext fun x => ?_
  dsimp only [weilMap, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [sl2_one_10, sl2_one_00, sl2_one_01, ↓reduceIte, chiK_one, mul_zero, zero_mul,
    ψ.map_zero', one_mul, one_apply_eq_self]

private lemma weilMap_mul_c0_c0 {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    {K : Type u} [Field K] (ψ : NontrivialAddChar F K)
    {g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) F}
    (hc₁ : g₁.val 1 0 = 0) (hc₂ : g₂.val 1 0 = 0) (f : F → K) (x : F) :
    weilMap ψ (g₁ * g₂) f x = weilMap ψ g₁ (weilMap ψ g₂ f) x := by
  have hd₂ : g₂.val 0 0 * g₂.val 1 1 = 1 := by
    have h := g₂.property; rw [Matrix.det_fin_two, hc₂, mul_zero, sub_zero] at h; exact h
  have hc₃ : (g₁ * g₂).val 1 0 = 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₁, hc₂,
      zero_mul, mul_zero, add_zero]
  have ha₃ : (g₁ * g₂).val 0 0 = g₁.val 0 0 * g₂.val 0 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₂,
      mul_zero, add_zero]
  have hb₃ : (g₁ * g₂).val 0 1 = g₁.val 0 0 * g₂.val 0 1 + g₁.val 0 1 * g₂.val 1 1 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  dsimp only [weilMap, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hc₃, hc₁, hc₂, ↓reduceIte, ha₃, hb₃, chiK_mul]
  have hexp :
      g₁.val 0 0 * g₂.val 0 0 * (g₁.val 0 0 * g₂.val 0 1 + g₁.val 0 1 * g₂.val 1 1) * x ^ 2 =
      g₁.val 0 0 * g₁.val 0 1 * x ^ 2 + g₂.val 0 0 * g₂.val 0 1 * (g₁.val 0 0 * x) ^ 2 := by
    linear_combination g₁.val 0 0 * g₁.val 0 1 * x ^ 2 * hd₂
  rw [hexp, ψ.map_add', show g₂.val 0 0 * (g₁.val 0 0 * x) = g₁.val 0 0 * g₂.val 0 0 * x by ring]
  ring

private lemma weilMap_mul_c0_cne {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    {K : Type u} [Field K] (ψ : NontrivialAddChar F K)
    {g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) F}
    (hc₁ : g₁.val 1 0 = 0) (hc₂ : g₂.val 1 0 ≠ 0) (f : F → K) (x : F) :
    weilMap ψ (g₁ * g₂) f x = weilMap ψ g₁ (weilMap ψ g₂ f) x := by
  obtain ⟨ha₁, hinv₁⟩ := sl2_upper_diag_inv hc₁
  have hc₃ : (g₁ * g₂).val 1 0 = (g₁.val 0 0)⁻¹ * g₂.val 1 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₁, zero_mul,
      zero_add, hinv₁]
  have hc₃_ne : (g₁ * g₂).val 1 0 ≠ 0 := by rw [hc₃]; exact mul_ne_zero (inv_ne_zero ha₁) hc₂
  have ha₃ : (g₁ * g₂).val 0 0 = g₁.val 0 0 * g₂.val 0 0 + g₁.val 0 1 * g₂.val 1 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hd₃ : (g₁ * g₂).val 1 1 = (g₁.val 0 0)⁻¹ * g₂.val 1 1 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₁, zero_mul,
      zero_add, hinv₁]
  dsimp only [weilMap, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hc₃_ne, hc₁, hc₂, ↓reduceIte]
  rw [hc₃, ha₃, hd₃, chiK_mul, chiK_inv ha₁]
  have hpre : chiK F K (g₁.val 0 0) * ψ.toFun (g₁.val 0 0 * g₁.val 0 1 * x ^ 2) *
      (chiK F K (g₂.val 1 0) * (gaussSum ψ)⁻¹ *
        ∑ y : F, ψ.toFun ((g₂.val 0 0 * (g₁.val 0 0 * x) ^ 2 - 2 * (g₁.val 0 0 * x) * y +
          g₂.val 1 1 * y ^ 2) / g₂.val 1 0) * f y) =
      chiK F K (g₁.val 0 0) * chiK F K (g₂.val 1 0) * (gaussSum ψ)⁻¹ *
        ∑ y : F, ψ.toFun (g₁.val 0 0 * g₁.val 0 1 * x ^ 2) *
          (ψ.toFun ((g₂.val 0 0 * (g₁.val 0 0 * x) ^ 2 - 2 * (g₁.val 0 0 * x) * y +
            g₂.val 1 1 * y ^ 2) / g₂.val 1 0) * f y) := by
    rw [← Finset.mul_sum]; ring
  rw [hpre]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, ← ψ.map_add']
  congr 2
  field_simp [ha₁, hc₂]; ring

private lemma weilMap_mul_cne_c0 {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    {K : Type u} [Field K] (ψ : NontrivialAddChar F K)
    {g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) F}
    (hc₁ : g₁.val 1 0 ≠ 0) (hc₂ : g₂.val 1 0 = 0) (f : F → K) (x : F) :
    weilMap ψ (g₁ * g₂) f x = weilMap ψ g₁ (weilMap ψ g₂ f) x := by
  obtain ⟨ha₂, hinv₂⟩ := sl2_upper_diag_inv hc₂
  have hc₃ : (g₁ * g₂).val 1 0 = g₁.val 1 0 * g₂.val 0 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₂,
      mul_zero, add_zero]
  have hc₃_ne : (g₁ * g₂).val 1 0 ≠ 0 := by rw [hc₃]; exact mul_ne_zero hc₁ ha₂
  have ha₃ : (g₁ * g₂).val 0 0 = g₁.val 0 0 * g₂.val 0 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₂,
      mul_zero, add_zero]
  have hd₃ : (g₁ * g₂).val 1 1 = g₁.val 1 0 * g₂.val 0 1 + g₁.val 1 1 * (g₂.val 0 0)⁻¹ := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hinv₂]
  dsimp only [weilMap, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hc₃_ne, hc₁, hc₂, ↓reduceIte]
  rw [hc₃, ha₃, hd₃, chiK_mul]
  have hsum : ∑ y : F,
      ψ.toFun ((g₁.val 0 0 * x ^ 2 - 2 * x * y + g₁.val 1 1 * y ^ 2) / g₁.val 1 0) *
        (chiK F K (g₂.val 0 0) * ψ.toFun (g₂.val 0 0 * g₂.val 0 1 * y ^ 2) *
          f (g₂.val 0 0 * y)) =
      chiK F K (g₂.val 0 0) * ∑ z : F,
        ψ.toFun ((g₁.val 0 0 * g₂.val 0 0 * x ^ 2 - 2 * x * z +
          (g₁.val 1 0 * g₂.val 0 1 + g₁.val 1 1 * (g₂.val 0 0)⁻¹) * z ^ 2) /
          (g₁.val 1 0 * g₂.val 0 0)) * f z := by
    conv_rhs => rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (g₂.val 0 0) ha₂) _ _ fun y => ?_
    simp only [Equiv.mulLeft₀_apply]
    have hmul : ψ.toFun ((g₁.val 0 0 * x ^ 2 - 2 * x * y + g₁.val 1 1 * y ^ 2) / g₁.val 1 0) *
        (chiK F K (g₂.val 0 0) * ψ.toFun (g₂.val 0 0 * g₂.val 0 1 * y ^ 2) *
          f (g₂.val 0 0 * y)) =
        chiK F K (g₂.val 0 0) *
          ((ψ.toFun ((g₁.val 0 0 * x ^ 2 - 2 * x * y + g₁.val 1 1 * y ^ 2) / g₁.val 1 0) *
            ψ.toFun (g₂.val 0 0 * g₂.val 0 1 * y ^ 2)) * f (g₂.val 0 0 * y)) := by ring
    rw [hmul, ← ψ.map_add']
    congr 3
    field_simp [hc₁, ha₂]; ring
  rw [hsum]; ring

private lemma weilMap_comp_cne_cne {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    {K : Type u} [Field K] (ψ : NontrivialAddChar F K)
    {g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) F}
    (hc₁ : g₁.val 1 0 ≠ 0) (hc₂ : g₂.val 1 0 ≠ 0) (f : F → K) (x : F) :
    weilMap ψ g₁ (weilMap ψ g₂ f) x =
      chiK F K (g₁.val 1 0) * chiK F K (g₂.val 1 0) * (gaussSum ψ ^ 2)⁻¹ *
        ∑ z : F, f z * ψ.toFun (g₁.val 0 0 / g₁.val 1 0 * x ^ 2 +
            g₂.val 1 1 / g₂.val 1 0 * z ^ 2) *
          ∑ y : F, ψ.toFun (((g₁ * g₂).val 1 0 / (g₁.val 1 0 * g₂.val 1 0)) * y ^ 2 -
            2 * (x / g₁.val 1 0 + z / g₂.val 1 0) * y) := by
  have hc3_def : (g₁ * g₂).val 1 0 =
      g₁.val 1 0 * g₂.val 0 0 + g₁.val 1 1 * g₂.val 1 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  dsimp only [weilMap, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hc₁, hc₂, ↓reduceIte]
  have hpull : ∀ y : F,
      ψ.toFun ((g₁.val 0 0 * x ^ 2 - 2 * x * y + g₁.val 1 1 * y ^ 2) / g₁.val 1 0) *
        (chiK F K (g₂.val 1 0) * (gaussSum ψ)⁻¹ *
          ∑ z : F, ψ.toFun ((g₂.val 0 0 * y ^ 2 - 2 * y * z + g₂.val 1 1 * z ^ 2) / g₂.val 1 0) *
            f z) =
      chiK F K (g₂.val 1 0) * (gaussSum ψ)⁻¹ *
        ∑ z : F, f z *
          ψ.toFun (g₁.val 0 0 / g₁.val 1 0 * x ^ 2 + g₂.val 1 1 / g₂.val 1 0 * z ^ 2) *
          ψ.toFun (((g₁ * g₂).val 1 0 / (g₁.val 1 0 * g₂.val 1 0)) * y ^ 2 -
            2 * (x / g₁.val 1 0 + z / g₂.val 1 0) * y) := by
    intro y
    rw [← mul_assoc, mul_comm (ψ.toFun _), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    have hcomm : ψ.toFun ((g₁.val 0 0 * x ^ 2 - 2 * x * y + g₁.val 1 1 * y ^ 2) / g₁.val 1 0) *
        (ψ.toFun ((g₂.val 0 0 * y ^ 2 - 2 * y * z + g₂.val 1 1 * z ^ 2) / g₂.val 1 0) * f z) =
        f z * (ψ.toFun ((g₁.val 0 0 * x ^ 2 - 2 * x * y + g₁.val 1 1 * y ^ 2) / g₁.val 1 0) *
          ψ.toFun ((g₂.val 0 0 * y ^ 2 - 2 * y * z + g₂.val 1 1 * z ^ 2) / g₂.val 1 0)) := by ring
    rw [hcomm, ← ψ.map_add', mul_assoc (f z), ← ψ.map_add']
    congr 2
    rw [hc3_def]; field_simp [hc₁, hc₂]; ring
  simp only [hpull, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hfactor :
      ∑ z : F, ∑ y : F,
        f z * ψ.toFun (g₁.val 0 0 / g₁.val 1 0 * x ^ 2 + g₂.val 1 1 / g₂.val 1 0 * z ^ 2) *
          ψ.toFun (((g₁ * g₂).val 1 0 / (g₁.val 1 0 * g₂.val 1 0)) * y ^ 2 -
            2 * (x / g₁.val 1 0 + z / g₂.val 1 0) * y) =
      ∑ z : F,
        f z * ψ.toFun (g₁.val 0 0 / g₁.val 1 0 * x ^ 2 + g₂.val 1 1 / g₂.val 1 0 * z ^ 2) *
          ∑ y : F, ψ.toFun (((g₁ * g₂).val 1 0 / (g₁.val 1 0 * g₂.val 1 0)) * y ^ 2 -
            2 * (x / g₁.val 1 0 + z / g₂.val 1 0) * y) :=
    Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
  rw [hfactor, sq (gaussSum ψ), mul_inv]
  ring

private lemma sl2_mul_cne_cne_c30_rels {F : Type v} [Field F]
    {g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) F}
    (hc₁ : g₁.val 1 0 ≠ 0) (hc₃ : (g₁ * g₂).val 1 0 = 0) :
    (g₁ * g₂).val 0 0 = -(g₂.val 1 0 / g₁.val 1 0) ∧
    (g₁ * g₂).val 0 0 * (g₁ * g₂).val 0 1 =
      g₁.val 0 0 / g₁.val 1 0 + g₂.val 1 1 * (g₂.val 1 0 / g₁.val 1 0 ^ 2) := by
  have hdet₁ : g₁.val 0 0 * g₁.val 1 1 - g₁.val 0 1 * g₁.val 1 0 = 1 := by
    have h := g₁.property; rw [Matrix.det_fin_two] at h; exact h
  have hdet₂ : g₂.val 0 0 * g₂.val 1 1 - g₂.val 0 1 * g₂.val 1 0 = 1 := by
    have h := g₂.property; rw [Matrix.det_fin_two] at h; exact h
  have hc3_rel : g₁.val 1 0 * g₂.val 0 0 + g₁.val 1 1 * g₂.val 1 0 = 0 := by
    simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using hc₃
  have ha₃_eq : (g₁ * g₂).val 0 0 = -(g₂.val 1 0 / g₁.val 1 0) := by
    have h : g₁.val 1 0 * (g₁ * g₂).val 0 0 = -g₂.val 1 0 := by
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination g₁.val 0 0 * hc3_rel - g₂.val 1 0 * hdet₁
    field_simp [hc₁]; linear_combination h
  refine ⟨ha₃_eq, ?_⟩
  rw [ha₃_eq]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp [hc₁]
  linear_combination g₁.val 0 0 * g₁.val 1 0 * hdet₂ + g₂.val 1 1 * g₂.val 1 0 * hdet₁ -
    g₁.val 0 0 * g₂.val 1 1 * hc3_rel

private lemma weilMap_mul_cne_cne_c30 {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (hcharK : (ringChar F : K) ≠ 0)
    (ψ : NontrivialAddChar F K) {g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) F}
    (hc₁ : g₁.val 1 0 ≠ 0) (hc₂ : g₂.val 1 0 ≠ 0) (hc₃ : (g₁ * g₂).val 1 0 = 0)
    (f : F → K) (x : F) :
    weilMap ψ (g₁ * g₂) f x = weilMap ψ g₁ (weilMap ψ g₂ f) x := by
  obtain ⟨ha₃_eq, hb₃_rel⟩ := sl2_mul_cne_cne_c30_rels hc₁ hc₃
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
  rw [weilMap_comp_cne_cne ψ hc₁ hc₂]
  dsimp only [weilMap, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hc₃, ↓reduceIte, zero_div, zero_mul, zero_sub]
  have hneg_lin : ∀ z y : F,
      -(2 * (x / g₁.val 1 0 + z / g₂.val 1 0) * y) =
      (-2 * (x / g₁.val 1 0 + z / g₂.val 1 0)) * y := fun _ _ => by ring
  simp only [hneg_lin, ψ.sum_mul_eq]
  let z₀ : F := (g₁ * g₂).val 0 0 * x
  rw [Finset.sum_eq_single z₀]
  · have hzero : -2 * (x / g₁.val 1 0 + z₀ / g₂.val 1 0) = 0 := by
      dsimp only [z₀]; rw [ha₃_eq]; field_simp [hc₁, hc₂]; ring
    simp only [hzero, ↓reduceIte, gaussSum_sq hF ψ]
    have hpre : chiK F K (g₁.val 1 0) * chiK F K (g₂.val 1 0) *
        (chiK F K (-1) * (Fintype.card F : K))⁻¹ * (Fintype.card F : K) =
        chiK F K ((g₁ * g₂).val 0 0) := by
      have hcardK : (Fintype.card F : K) ≠ 0 := card_F_cast_ne_zero hcharK
      have hchi_m1 : (chiK F K (-1))⁻¹ = chiK F K (-1) := by
        have hsq : chiK F K (-1) * chiK F K (-1) = 1 := by
          simpa only [sq] using chiK_sq_eq_one (F := F) (K := K) (neg_ne_zero.mpr one_ne_zero)
        exact (eq_inv_of_mul_eq_one_left hsq).symm
      rw [mul_inv, hchi_m1, ha₃_eq, show -(g₂.val 1 0 / g₁.val 1 0) =
        (-1) * g₂.val 1 0 * (g₁.val 1 0)⁻¹ by ring, chiK_mul, chiK_mul, chiK_inv hc₁]
      field_simp [hcardK]
    have hexp : g₁.val 0 0 / g₁.val 1 0 * x ^ 2 + g₂.val 1 1 / g₂.val 1 0 * z₀ ^ 2 =
        (g₁ * g₂).val 0 0 * (g₁ * g₂).val 0 1 * x ^ 2 := by
      dsimp only [z₀]; rw [hb₃_rel, ha₃_eq]; field_simp [hc₁, hc₂]
    rw [hexp, ← hpre]; ring
  · intro z _ hz
    have hne : -2 * (x / g₁.val 1 0 + z / g₂.val 1 0) ≠ 0 := fun h0 => hz <| by
      have hsum0 : x / g₁.val 1 0 + z / g₂.val 1 0 = 0 :=
        (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr h2F)
      dsimp only [z₀]; rw [ha₃_eq]; field_simp [hc₁, hc₂] at hsum0 ⊢; linear_combination hsum0
    simp only [hne, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma div_sub_div_mul_eq_div {F : Type v} [Field F] {a c₁ c₂ c₃ t : F}
    (hc₁ : c₁ ≠ 0) (hc₃ : c₃ ≠ 0) (hnum : a * c₃ - c₂ = c₁ * t) :
    a / c₁ - c₂ / (c₁ * c₃) = t / c₃ := by
  rw [div_sub_div _ _ hc₁ (mul_ne_zero hc₁ hc₃),
    div_eq_div_iff (mul_ne_zero hc₁ (mul_ne_zero hc₁ hc₃)) hc₃]
  linear_combination c₁ * c₃ * hnum

private lemma weilMap_mul_cne_cne_c3ne_term {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (ψ : NontrivialAddChar F K)
    {g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) F}
    (hc₁ : g₁.val 1 0 ≠ 0) (hc₂ : g₂.val 1 0 ≠ 0) (hc₃ : (g₁ * g₂).val 1 0 ≠ 0)
    (f : F → K) (x z : F) :
    f z * ψ.toFun (g₁.val 0 0 / g₁.val 1 0 * x ^ 2 + g₂.val 1 1 / g₂.val 1 0 * z ^ 2) *
      ∑ y : F, ψ.toFun (((g₁ * g₂).val 1 0 / (g₁.val 1 0 * g₂.val 1 0)) * y ^ 2 -
        2 * (x / g₁.val 1 0 + z / g₂.val 1 0) * y) =
    chiK F K ((g₁ * g₂).val 1 0 / (g₁.val 1 0 * g₂.val 1 0)) * gaussSum ψ *
      (ψ.toFun (((g₁ * g₂).val 0 0 * x ^ 2 - 2 * x * z + (g₁ * g₂).val 1 1 * z ^ 2) /
        (g₁ * g₂).val 1 0) * f z) := by
  have hdet₁ : g₁.val 0 0 * g₁.val 1 1 - g₁.val 0 1 * g₁.val 1 0 = 1 := by
    have h := g₁.property; rw [Matrix.det_fin_two] at h; exact h
  have hdet₂ : g₂.val 0 0 * g₂.val 1 1 - g₂.val 0 1 * g₂.val 1 0 = 1 := by
    have h := g₂.property; rw [Matrix.det_fin_two] at h; exact h
  let c₃ := (g₁ * g₂).val 1 0
  have hc3_def : c₃ = g₁.val 1 0 * g₂.val 0 0 + g₁.val 1 1 * g₂.val 1 0 := by
    simp only [c₃, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  let u : F := c₃ / (g₁.val 1 0 * g₂.val 1 0)
  have hu : u ≠ 0 := div_ne_zero hc₃ (mul_ne_zero hc₁ hc₂)
  rw [gaussSum_quad hF ψ hu (x / g₁.val 1 0 + z / g₂.val 1 0)]
  have hrearr :
      f z * ψ.toFun (g₁.val 0 0 / g₁.val 1 0 * x ^ 2 + g₂.val 1 1 / g₂.val 1 0 * z ^ 2) *
        (ψ.toFun (-((x / g₁.val 1 0 + z / g₂.val 1 0) ^ 2 / u)) * chiK F K u * gaussSum ψ) =
      chiK F K u * gaussSum ψ *
        ((ψ.toFun (g₁.val 0 0 / g₁.val 1 0 * x ^ 2 + g₂.val 1 1 / g₂.val 1 0 * z ^ 2) *
          ψ.toFun (-((x / g₁.val 1 0 + z / g₂.val 1 0) ^ 2 / u))) * f z) := by ring
  rw [hrearr, ← ψ.map_add']
  congr 3
  have ha₃ : (g₁ * g₂).val 0 0 = g₁.val 0 0 * g₂.val 0 0 + g₁.val 0 1 * g₂.val 1 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hd₃ : (g₁ * g₂).val 1 1 = g₁.val 1 0 * g₂.val 0 1 + g₁.val 1 1 * g₂.val 1 1 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  dsimp only [u]; rw [ha₃, hd₃]
  have hsplit : g₁.val 0 0 / g₁.val 1 0 * x ^ 2 + g₂.val 1 1 / g₂.val 1 0 * z ^ 2 +
      -((x / g₁.val 1 0 + z / g₂.val 1 0) ^ 2 / (c₃ / (g₁.val 1 0 * g₂.val 1 0))) =
      (g₁.val 0 0 / g₁.val 1 0 - g₂.val 1 0 / (g₁.val 1 0 * c₃)) * x ^ 2 -
      2 * x * z / c₃ +
      (g₂.val 1 1 / g₂.val 1 0 - g₁.val 1 0 / (g₂.val 1 0 * c₃)) * z ^ 2 := by
    field_simp [hc₁, hc₂, hc₃]; ring
  rw [hsplit,
    div_sub_div_mul_eq_div (t := g₁.val 0 0 * g₂.val 0 0 + g₁.val 0 1 * g₂.val 1 0) hc₁ hc₃
      (by linear_combination g₁.val 0 0 * hc3_def + g₂.val 1 0 * hdet₁),
    div_sub_div_mul_eq_div (t := g₁.val 1 0 * g₂.val 0 1 + g₁.val 1 1 * g₂.val 1 1) hc₂ hc₃
      (by linear_combination g₂.val 1 1 * hc3_def + g₁.val 1 0 * hdet₂)]
  dsimp only [c₃]; field_simp [hc₃]

private lemma weilMap_mul_cne_cne_c3ne {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (hcharK : (ringChar F : K) ≠ 0)
    (ψ : NontrivialAddChar F K) {g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) F}
    (hc₁ : g₁.val 1 0 ≠ 0) (hc₂ : g₂.val 1 0 ≠ 0) (hc₃ : (g₁ * g₂).val 1 0 ≠ 0)
    (f : F → K) (x : F) :
    weilMap ψ (g₁ * g₂) f x = weilMap ψ g₁ (weilMap ψ g₂ f) x := by
  let c₃ := (g₁ * g₂).val 1 0
  let u : F := c₃ / (g₁.val 1 0 * g₂.val 1 0)
  have hG_ne : gaussSum ψ ≠ 0 := gaussSum_ne_zero hF hcharK ψ
  rw [weilMap_comp_cne_cne ψ hc₁ hc₂]
  dsimp only [weilMap, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hc₃, ↓reduceIte]
  rw [Finset.sum_congr rfl fun z _ => weilMap_mul_cne_cne_c3ne_term hF ψ hc₁ hc₂ hc₃ f x z,
    ← Finset.mul_sum]
  have hpre : chiK F K (g₁.val 1 0) * chiK F K (g₂.val 1 0) * (gaussSum ψ ^ 2)⁻¹ *
      (chiK F K u * gaussSum ψ) = chiK F K c₃ * (gaussSum ψ)⁻¹ := by
    have hchi_u : chiK F K u = chiK F K c₃ * chiK F K (g₁.val 1 0) * chiK F K (g₂.val 1 0) := by
      dsimp only [u]
      rw [div_eq_mul_inv, chiK_mul, chiK_inv (mul_ne_zero hc₁ hc₂), chiK_mul, mul_assoc]
    rw [hchi_u, show chiK F K (g₁.val 1 0) * chiK F K (g₂.val 1 0) * (gaussSum ψ ^ 2)⁻¹ *
        (chiK F K c₃ * chiK F K (g₁.val 1 0) * chiK F K (g₂.val 1 0) * gaussSum ψ) =
        (chiK F K (g₁.val 1 0) ^ 2) * (chiK F K (g₂.val 1 0) ^ 2) * chiK F K c₃ *
        ((gaussSum ψ ^ 2)⁻¹ * gaussSum ψ) by ring,
      chiK_sq_eq_one hc₁, chiK_sq_eq_one hc₂, one_mul, one_mul]
    congr 1; field_simp [hG_ne]
  rw [← mul_assoc, hpre]

private def weilRep {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (hcharK : (ringChar F : K) ≠ 0)
    (ψ : NontrivialAddChar F K) :
    Representation K (Matrix.SpecialLinearGroup (Fin 2) F) (F → K) where
  toFun := weilMap ψ
  map_one' := weilMap_one ψ
  map_mul' g₁ g₂ := by
    refine LinearMap.ext fun f => funext fun x => ?_
    by_cases hc₁ : g₁.val 1 0 = 0
    · by_cases hc₂ : g₂.val 1 0 = 0
      · exact weilMap_mul_c0_c0 ψ hc₁ hc₂ f x
      · exact weilMap_mul_c0_cne ψ hc₁ hc₂ f x
    · by_cases hc₂ : g₂.val 1 0 = 0
      · exact weilMap_mul_cne_c0 ψ hc₁ hc₂ f x
      · by_cases hc₃ : (g₁ * g₂).val 1 0 = 0
        · exact weilMap_mul_cne_cne_c30 hF hcharK ψ hc₁ hc₂ hc₃ f x
        · exact weilMap_mul_cne_cne_c3ne hF hcharK ψ hc₁ hc₂ hc₃ f x

private lemma weilRep_neg_arg {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (hcharK : (ringChar F : K) ≠ 0)
    (ψ : NontrivialAddChar F K) (g : Matrix.SpecialLinearGroup (Fin 2) F)
    (f : F → K) (x : F) :
    weilRep hF hcharK ψ g f (-x) = weilRep hF hcharK ψ g (fun y => f (-y)) x := by
  dsimp only [weilRep, MonoidHom.coe_mk, OneHom.coe_mk, weilMap, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · simp only [neg_sq, mul_neg]
  · congr 1
    refine (Fintype.sum_equiv (Equiv.neg F) _ _ fun y => ?_).symm
    simp only [Equiv.neg_apply]
    congr 2; ring

private lemma weilRep_neg_one_apply {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (hcharK : (ringChar F : K) ≠ 0)
    (ψ : NontrivialAddChar F K) (f : F → K) (x : F) :
    weilRep hF hcharK ψ (-1) f x = chiK F K (-1) * f (-x) := by
  dsimp only [weilRep, MonoidHom.coe_mk, OneHom.coe_mk, weilMap, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [sl2_neg_one_10, sl2_neg_one_00, sl2_neg_one_01, ↓reduceIte, mul_zero, zero_mul,
    ψ.map_zero', mul_one, neg_mul, one_mul]

private def weilOddSub {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (hcharK : (ringChar F : K) ≠ 0)
    (ψ : NontrivialAddChar F K) : Subrepresentation (weilRep hF hcharK ψ) where
  toSubmodule :=
    { carrier := {f : F → K | ∀ x : F, f (-x) = -f x}
      zero_mem' := fun _ => neg_zero.symm
      add_mem' := fun {f₁ f₂} h₁ h₂ x => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at h₁ h₂ ⊢
        rw [h₁ x, h₂ x, neg_add]
      smul_mem' := fun r f hf x => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hf ⊢
        rw [hf x, mul_neg] }
  apply_mem_toSubmodule g f hf x := by
    rw [weilRep_neg_arg]
    have hneg : (fun y => f (-y)) = -f := funext hf
    rw [hneg, map_neg, Pi.neg_apply]

private def weilEvenSub {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (hcharK : (ringChar F : K) ≠ 0)
    (ψ : NontrivialAddChar F K) : Subrepresentation (weilRep hF hcharK ψ) where
  toSubmodule :=
    { carrier := {f : F → K | ∀ x : F, f (-x) = f x}
      zero_mem' := fun _ => rfl
      add_mem' := fun {f₁ f₂} h₁ h₂ x => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at h₁ h₂ ⊢
        rw [h₁ x, h₂ x]
      smul_mem' := fun r f hf x => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hf ⊢
        rw [hf x] }
  apply_mem_toSubmodule g f hf x := by
    rw [weilRep_neg_arg]
    have hpos : (fun y => f (-y)) = f := funext hf
    rw [hpos]

private lemma half_pos_set {F : Type v} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) :
    ∃ P : Finset F,
      (0 : F) ∉ P ∧
      (∀ x : F, x ∈ P → -x ∉ P) ∧
      (∀ x : F, x ≠ 0 → x ∈ P ∨ -x ∈ P) ∧
      #P = (Fintype.card F - 1) / 2 := by
  classical
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let P : Finset F := Finset.univ.filter (fun x : F => x ≠ 0 ∧ e x < e (-x))
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
  have hneg_ne : ∀ x : F, x ≠ 0 → -x ≠ x := fun x hx h =>
    (mul_eq_zero.mp (by rw [two_mul]; exact add_eq_zero_iff_neg_eq.mpr h)).elim h2F hx
  have h0 : (0 : F) ∉ P := by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_true_eq_false,
      false_and, not_false_eq_true]
  have hdisj : ∀ x : F, x ∈ P → -x ∉ P := by
    intro x hx hnx
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg] at hx hnx
    exact lt_asymm hx.2 hnx.2
  have hcov : ∀ x : F, x ≠ 0 → x ∈ P ∨ -x ∈ P := by
    intro x hx
    have hne : e x ≠ e (-x) := fun h => hneg_ne x hx (e.injective h).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hx, hlt⟩
    · right; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg]
      exact ⟨neg_ne_zero.mpr hx, hgt⟩
  have hcard : #P = (Fintype.card F - 1) / 2 := by
    let Q : Finset F := P.image Neg.neg
    have hPQ_disj : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro x hx hqx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hqx
      exact hdisj y hy hx
    have hPQ_union : P ∪ Q = Finset.univ.erase (0 : F) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        Q]
      constructor
      · rintro (hx | ⟨y, hy, rfl⟩)
        · exact fun h0' => h0 (h0' ▸ hx)
        · exact fun h0' => h0 (neg_eq_zero.mp h0' ▸ hy)
      · intro hx
        rcases hcov x hx with h | h
        · exact Or.inl h
        · exact Or.inr ⟨-x, h, neg_neg x⟩
    have hcardQ : #Q = #P := Finset.card_image_of_injective P neg_injective
    have hsum : #P + #Q = Fintype.card F - 1 := by
      rw [← Finset.card_union_of_disjoint hPQ_disj, hPQ_union,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    omega
  exact ⟨P, h0, hdisj, hcov, hcard⟩

private lemma finrank_weilOddSub {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (h2K : (2 : K) ≠ 0)
    (hcharK : (ringChar F : K) ≠ 0) (ψ : NontrivialAddChar F K) :
    Module.finrank K (weilOddSub hF hcharK ψ).toSubmodule = (Fintype.card F - 1) / 2 := by
  obtain ⟨P, _, hdisj, hcov, hcard⟩ := half_pos_set hF
  let e : (weilOddSub hF hcharK ψ).toSubmodule ≃ₗ[K] (P → K) :=
    { toFun := fun f x => f.val x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g =>
        ⟨fun x => if hx : x ∈ P then g ⟨x, hx⟩ else if hnx : -x ∈ P then -g ⟨-x, hnx⟩ else 0,
          by
            intro x
            by_cases hx : x ∈ P
            · have hnx : -x ∉ P := hdisj x hx
              simp only [hx, hnx, ↓reduceDIte, neg_neg]
            · by_cases hnx : -x ∈ P
              · simp only [hx, hnx, ↓reduceDIte, neg_neg]
              · simp only [hx, hnx, ↓reduceDIte, neg_neg, neg_zero]⟩
      left_inv := fun f => by
        apply Subtype.ext
        ext x
        by_cases hx : x ∈ P
        · simp only [hx, ↓reduceDIte]
        · by_cases hnx : -x ∈ P
          · simp only [hx, hnx, ↓reduceDIte]
            have hf := f.property (-x)
            rw [neg_neg] at hf
            exact hf.symm
          · simp only [hx, hnx, ↓reduceDIte]
            have hx0 : x = 0 := by
              by_contra hne; exact (hcov x hne).elim hx hnx
            subst hx0
            have hf0 := f.property 0
            rw [neg_zero] at hf0
            have h2f : (2 : K) * f.val 0 = 0 := by
              rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hf0
            exact ((mul_eq_zero.mp h2f).resolve_left h2K).symm
      right_inv := fun g => by
        ext ⟨x, hx⟩
        simp only [hx, ↓reduceDIte] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe, hcard]

private lemma finrank_weilEvenSub {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (hcharK : (ringChar F : K) ≠ 0)
    (ψ : NontrivialAddChar F K) :
    Module.finrank K (weilEvenSub hF hcharK ψ).toSubmodule = (Fintype.card F + 1) / 2 := by
  obtain ⟨P, h0, hdisj, hcov, hcard⟩ := half_pos_set hF
  let e : (weilEvenSub hF hcharK ψ).toSubmodule ≃ₗ[K] (Option P → K) :=
    { toFun := fun f o => match o with | none => f.val 0 | some x => f.val x.val
      map_add' := fun _ _ => by ext o; cases o <;> rfl
      map_smul' := fun _ _ => by ext o; cases o <;> rfl
      invFun := fun g =>
        ⟨fun x => if hx : x ∈ P then g (some ⟨x, hx⟩)
            else if hnx : -x ∈ P then g (some ⟨-x, hnx⟩) else g none,
          by
            intro x
            by_cases hx : x ∈ P
            · have hnx : -x ∉ P := hdisj x hx
              simp only [hx, hnx, ↓reduceDIte, neg_neg]
            · by_cases hnx : -x ∈ P
              · simp only [hx, hnx, ↓reduceDIte]
              · simp only [hx, hnx, ↓reduceDIte, neg_neg]⟩
      left_inv := fun f => by
        apply Subtype.ext
        ext x
        by_cases hx : x ∈ P
        · simp only [hx, ↓reduceDIte]
        · by_cases hnx : -x ∈ P
          · simp only [hx, hnx, ↓reduceDIte]
            have hf := f.property (-x)
            rw [neg_neg] at hf
            exact hf.symm
          · simp only [hx, hnx, ↓reduceDIte]
            have hx0 : x = 0 := by
              by_contra hne; exact (hcov x hne).elim hx hnx
            subst hx0; rfl
      right_inv := fun g => by
        ext o
        cases o with
        | none => simp only [h0, neg_zero, ↓reduceDIte]
        | some x => simp only [x.property, ↓reduceDIte] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_option, Fintype.card_coe, hcard]
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  omega

private lemma weilRep_fixed_implies_zero_off_zero {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (hcharK : (ringChar F : K) ≠ 0)
    (ψ : NontrivialAddChar F K) {f : F → K}
    (hfix : ∀ b : F, weilRep hF hcharK ψ (sl2U b) f = f) {x : F} (hx : x ≠ 0) :
    f x = 0 := by
  obtain ⟨t, ht⟩ := ψ.exists_ne_one'
  let b : F := t / (x ^ 2)
  have h1 := congrFun (hfix b) x
  dsimp only [weilRep, MonoidHom.coe_mk, OneHom.coe_mk, weilMap, LinearMap.coe_mk,
    AddHom.coe_mk] at h1
  simp only [sl2U, sl2Mk_10, sl2Mk_00, sl2Mk_01, ↓reduceIte, chiK_one, one_mul] at h1
  have hbx : b * x ^ 2 = t := div_mul_cancel₀ t (pow_ne_zero 2 hx)
  rw [hbx] at h1
  have hzero : (ψ.toFun t - 1) * f x = 0 := by linear_combination h1
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ht)

private lemma exists_nonzero_fixed_of_subrep_trivial {F : Type v} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {K : Type u} [Field K]
    (hcharK : (ringChar F : K) ≠ 0) (ψ : NontrivialAddChar F K)
    {sub : Subrepresentation (weilRep hF hcharK ψ)}
    {σ : Subrepresentation sub.toRepresentation} (hσ : σ ≠ ⊥)
    (htriv : ∀ g, σ.toRepresentation g = 1) :
    ∃ v : sub.toSubmodule, v ≠ 0 ∧ ∀ g, weilRep hF hcharK ψ g v.val = v.val := by
  have hsub_ne : σ.toSubmodule ≠ ⊥ := fun h => hσ (Subrepresentation.ext h)
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub_ne
  refine ⟨v, hv_ne, fun g => ?_⟩
  have h1 := LinearMap.congr_fun (htriv g) ⟨v, hv_mem⟩
  exact congrArg (fun w : σ.toSubmodule => w.val.val) h1

private lemma weilOdd_subrep_nontrivial {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (h2K : (2 : K) ≠ 0)
    (hcharK : (ringChar F : K) ≠ 0) (ψ : NontrivialAddChar F K)
    (σ : Subrepresentation (weilOddSub hF hcharK ψ).toRepresentation) (hσ : σ ≠ ⊥) :
    ∃ g, σ.toRepresentation g ≠ 1 := by
  by_contra hall
  push Not at hall
  obtain ⟨v, hv_ne, hfix_all⟩ := exists_nonzero_fixed_of_subrep_trivial hF hcharK ψ hσ hall
  apply hv_ne
  apply Subtype.ext
  ext x
  by_cases hx : x = 0
  · subst hx
    have hf0 := v.property 0
    rw [neg_zero] at hf0
    have h2f : (2 : K) * v.val 0 = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hf0
    exact (mul_eq_zero.mp h2f).resolve_left h2K
  · exact weilRep_fixed_implies_zero_off_zero hF hcharK ψ (fun b => hfix_all (sl2U b)) hx

private lemma weilEven_subrep_nontrivial {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] (hcharK : (ringChar F : K) ≠ 0)
    (ψ : NontrivialAddChar F K)
    (σ : Subrepresentation (weilEvenSub hF hcharK ψ).toRepresentation) (hσ : σ ≠ ⊥) :
    ∃ g, σ.toRepresentation g ≠ 1 := by
  by_contra hall
  push Not at hall
  obtain ⟨v, hv_ne, hfix_all⟩ := exists_nonzero_fixed_of_subrep_trivial hF hcharK ψ hσ hall
  have hv_off : ∀ x : F, x ≠ 0 → v.val x = 0 := fun x hx =>
    weilRep_fixed_implies_zero_off_zero hF hcharK ψ (fun b => hfix_all (sl2U b)) hx
  have hW : weilRep hF hcharK ψ sl2W v.val 1 = v.val 1 := congrFun (hfix_all sl2W) 1
  dsimp only [weilRep, MonoidHom.coe_mk, OneHom.coe_mk, weilMap, LinearMap.coe_mk,
    AddHom.coe_mk] at hW
  simp only [sl2W, sl2Mk_10, sl2Mk_00, sl2Mk_11, one_ne_zero, ↓reduceIte, chiK_one, one_mul,
    hv_off 1 one_ne_zero] at hW
  rw [Finset.sum_eq_single (0 : F)] at hW
  · simp only [zero_mul, mul_zero, sub_zero, add_zero, zero_div, ψ.map_zero', one_mul] at hW
    have hv0 : v.val 0 = 0 :=
      (mul_eq_zero.mp hW).resolve_left (inv_ne_zero (gaussSum_ne_zero hF hcharK ψ))
    apply hv_ne
    apply Subtype.ext
    ext x
    by_cases hx : x = 0
    · subst hx; exact hv0
    · exact hv_off x hx
  · intro y _ hy; rw [hv_off y hy, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private def conjRep {G : Type v} [Group G] {K : Type u} [Field K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (e : V ≃ₗ[K] W) : Representation K G W where
  toFun g := e.toLinearMap.comp ((ρ g).comp e.symm.toLinearMap)
  map_one' := by
    ext w; simp only [LinearMap.comp_apply, map_one, one_apply_eq_self,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  map_mul' g₁ g₂ := by
    ext w; simp only [LinearMap.comp_apply, map_mul, mul_apply_eq_comp,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

private lemma conjRep_isIrreducible {G : Type v} [Group G] {K : Type u} [Field K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ρ : Representation K G V} (hρ : ρ.IsIrreducible) (e : V ≃ₗ[K] W) :
    (conjRep ρ e).IsIrreducible := by
  let iso : Subrepresentation ρ ≃o Subrepresentation (conjRep ρ e) :=
    { toFun := fun σ =>
        { toSubmodule := σ.toSubmodule.map e.toLinearMap
          apply_mem_toSubmodule := fun g w hw => by
            rw [Submodule.mem_map] at hw ⊢
            obtain ⟨v, hv, rfl⟩ := hw
            refine ⟨ρ g v, σ.apply_mem_toSubmodule g hv, ?_⟩
            simp only [conjRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] }
      invFun := fun τ =>
        { toSubmodule := τ.toSubmodule.map e.symm.toLinearMap
          apply_mem_toSubmodule := fun g v hv => by
            rw [Submodule.mem_map] at hv ⊢
            obtain ⟨w, hw, rfl⟩ := hv
            refine ⟨conjRep ρ e g w, τ.apply_mem_toSubmodule g hw, ?_⟩
            simp only [conjRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] }
      left_inv := fun σ => Subrepresentation.ext (by
        ext v; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, exists_exists_and_eq_and,
          LinearEquiv.symm_apply_apply, exists_eq_right])
      right_inv := fun τ => Subrepresentation.ext (by
        ext w; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, exists_exists_and_eq_and,
          LinearEquiv.apply_symm_apply, exists_eq_right])
      map_rel_iff' := fun {σ₁ σ₂} => by
        constructor
        · intro h v hv
          have hv' : e v ∈ σ₂.toSubmodule.map e.toLinearMap :=
            h (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
          obtain ⟨v₂, hv₂, heq⟩ := Submodule.mem_map.mp hv'
          exact e.injective heq ▸ hv₂
        · intro h w hw
          obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
          exact Submodule.mem_map.mpr ⟨v, h hv, rfl⟩ }
  exact iso.isSimpleOrder_iff.mp hρ

private lemma conjRep_eq_smul_one {G : Type v} [Group G] {K : Type u} [Field K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ρ : Representation K G V} (e : V ≃ₗ[K] W) {g : G} {c : K}
    (h : ρ g = c • (1 : Module.End K V)) :
    conjRep ρ e g = c • (1 : Module.End K W) := by
  ext w
  simp only [conjRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply, h,
    LinearMap.smul_apply, one_apply_eq_self, map_smul, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]

private lemma conjRep_nontrivial {G : Type v} [Group G] {K : Type u} [Field K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ρ : Representation K G V} (e : V ≃ₗ[K] W) (h : ∃ g, ρ g ≠ 1) :
    ∃ g, conjRep ρ e g ≠ 1 := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, fun h1 => hg ?_⟩
  ext v
  have h2 := LinearMap.congr_fun h1 (e v)
  simp only [conjRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, one_apply_eq_self] at h2
  exact e.injective h2

/-- **Sharp `(q - 1) / 2`-Dimensional Weil Irrep of `SL₂(F)`:** over every finite field `F` of odd
characteristic and every algebraically closed field `K` with `(2 : K) ≠ 0` and
`(ringChar F : K) ≠ 0`, there exists a nontrivial irreducible `K`-representation of `SL₂(F)` of
exact dimension `(Fintype.card F - 1) / 2` on which `-1` acts as `+1` when `q % 4 = 3` and `-1`
when `q % 4 = 1`. -/
theorem exists_sl2_irred_half_sub_one (F : Type v) [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (K : Type u) [Field K] [IsAlgClosed K]
    (h2K : (2 : K) ≠ 0) (hcharK : (ringChar F : K) ≠ 0) :
    ∃ ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F)
        (Fin ((Fintype.card F - 1) / 2) → K),
      ρ.IsIrreducible ∧
      (∃ g, ρ g ≠ 1) ∧
      ρ (-1) = (if Fintype.card F % 4 = 3 then (1 : K) else -1) • (1 : Module.End K _) := by
  classical
  obtain ⟨ψ⟩ := exists_nontrivialAddChar F K hcharK
  let sub := weilOddSub hF hcharK ψ
  let ρ₀ := sub.toRepresentation
  have hdim : Module.finrank K sub.toSubmodule = (Fintype.card F - 1) / 2 :=
    finrank_weilOddSub hF h2K hcharK ψ
  have hge3 : 3 ≤ Fintype.card F := card_ge_three_of_ringChar_ne_two F hF
  have hpos : 0 < Module.finrank K sub.toSubmodule := by omega
  have htop_ne : (⊤ : Subrepresentation ρ₀) ≠ ⊥ := by
    intro h
    obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hmem : v ∈ (⊥ : Subrepresentation ρ₀) := h ▸ trivial
    exact hv hmem
  have hirred : ρ₀.IsIrreducible :=
    { exists_pair_ne := ⟨⊤, ⊥, htop_ne⟩
      eq_bot_or_eq_top := fun σ => by
        by_cases hσ : σ = ⊥
        · exact Or.inl hσ
        · right
          have hnt := weilOdd_subrep_nontrivial hF h2K hcharK ψ σ hσ
          have hge :=
            sl2_nontrivial_finrank_ge (V := σ.toSubmodule) hF hcharK σ.toRepresentation hnt
          have heq_sub : σ.toSubmodule = ⊤ :=
            Submodule.eq_top_of_finrank_eq
              (le_antisymm (Submodule.finrank_le _) (hdim.symm ▸ hge))
          exact Subrepresentation.ext heq_sub }
  have hnt₀ : ∃ g, ρ₀ g ≠ 1 := by
    obtain ⟨g, hg⟩ := weilOdd_subrep_nontrivial hF h2K hcharK ψ ⊤ htop_ne
    refine ⟨g, fun h1 => hg ?_⟩
    refine LinearMap.ext fun ⟨v, _⟩ => Subtype.ext ?_
    exact LinearMap.congr_fun h1 v
  have hneg₀ : ρ₀ (-1) =
      (if Fintype.card F % 4 = 3 then (1 : K) else -1) • (1 : Module.End K sub.toSubmodule) := by
    ext v x
    change weilRep hF hcharK ψ (-1) v.val x =
      (if Fintype.card F % 4 = 3 then (1 : K) else -1) * v.val x
    rw [weilRep_neg_one_apply, v.property x, chiK_neg_one_eq K]
    split_ifs <;> ring
  let e : sub.toSubmodule ≃ₗ[K] (Fin ((Fintype.card F - 1) / 2) → K) :=
    (Module.finBasisOfFinrankEq K sub.toSubmodule hdim).equivFun
  exact ⟨conjRep ρ₀ e, conjRep_isIrreducible hirred e, conjRep_nontrivial e hnt₀,
    conjRep_eq_smul_one e hneg₀⟩

private lemma weilEven_subrep_finrank_ge {F : Type v} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {K : Type u} [Field K] [IsAlgClosed K]
    (h2K : (2 : K) ≠ 0) (hcharK : (ringChar F : K) ≠ 0) (ψ : NontrivialAddChar F K)
    (hneg₀ : (weilEvenSub hF hcharK ψ).toRepresentation (-1) =
      (if Fintype.card F % 4 = 3 then (-1 : K) else 1) •
        (1 : Module.End K (weilEvenSub hF hcharK ψ).toSubmodule))
    (σ : Subrepresentation (weilEvenSub hF hcharK ψ).toRepresentation) (hσ : σ ≠ ⊥) :
    (Fintype.card F + 1) / 2 ≤ Module.finrank K σ.toSubmodule := by
  have hnt := weilEven_subrep_nontrivial hF hcharK ψ σ hσ
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  by_cases h3 : Fintype.card F % 4 = 3
  · have hneg_sub : σ.toRepresentation (-1) ≠ 1 := fun h1 => by
      have hsub_ne : σ.toSubmodule ≠ ⊥ := fun h => hσ (Subrepresentation.ext h)
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub_ne
      have hv1 : (weilEvenSub hF hcharK ψ).toRepresentation (-1) v = v := by
        have h' := congrArg Subtype.val (LinearMap.congr_fun h1 ⟨v, hv_mem⟩)
        rw [one_apply_eq_self] at h'; exact h'
      have hv2 := LinearMap.congr_fun hneg₀ v
      simp only [h3, ↓reduceIte, LinearMap.smul_apply, one_apply_eq_self, neg_smul, one_smul] at hv2
      have h2v : (2 : K) • v = 0 := by
        rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hv1.symm.trans hv2)
      exact hv_ne ((smul_eq_zero.mp h2v).resolve_left h2K)
    exact sl2_odd_central_finrank_ge_half_add_one (V := σ.toSubmodule) h3 hcharK
      σ.toRepresentation hneg_sub
  · have h1 : Fintype.card F % 4 = 1 := by omega
    have hev_sub : σ.toRepresentation (-1) = 1 := by
      refine LinearMap.ext fun ⟨v, _⟩ => Subtype.ext ?_
      have hv2 := LinearMap.congr_fun hneg₀ v
      simp only [h3, ↓reduceIte, one_smul] at hv2; exact hv2
    exact sl2_even_central_nontrivial_finrank_ge_half_add_one (V := σ.toSubmodule) h1 h2K
      hcharK σ.toRepresentation hnt hev_sub

/-- **Sharp `(q + 1) / 2`-Dimensional Weil Irrep of `SL₂(F)`:** over every finite field `F` of odd
characteristic and every algebraically closed field `K` with `(2 : K) ≠ 0` and
`(ringChar F : K) ≠ 0`, there exists a nontrivial irreducible `K`-representation of `SL₂(F)` of
exact dimension `(Fintype.card F + 1) / 2` on which `-1` acts as `-1` when `q % 4 = 3` and `+1`
when `q % 4 = 1`. -/
theorem exists_sl2_irred_half_add_one (F : Type v) [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (K : Type u) [Field K] [IsAlgClosed K]
    (h2K : (2 : K) ≠ 0) (hcharK : (ringChar F : K) ≠ 0) :
    ∃ ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F)
        (Fin ((Fintype.card F + 1) / 2) → K),
      ρ.IsIrreducible ∧
      (∃ g, ρ g ≠ 1) ∧
      ρ (-1) = (if Fintype.card F % 4 = 3 then (-1 : K) else 1) • (1 : Module.End K _) := by
  classical
  obtain ⟨ψ⟩ := exists_nontrivialAddChar F K hcharK
  let sub := weilEvenSub hF hcharK ψ
  let ρ₀ := sub.toRepresentation
  have hdim : Module.finrank K sub.toSubmodule = (Fintype.card F + 1) / 2 :=
    finrank_weilEvenSub hF hcharK ψ
  have hge3 : 3 ≤ Fintype.card F := card_ge_three_of_ringChar_ne_two F hF
  have hpos : 0 < Module.finrank K sub.toSubmodule := by omega
  have htop_ne : (⊤ : Subrepresentation ρ₀) ≠ ⊥ := fun h => by
    obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hmem : v ∈ (⊥ : Subrepresentation ρ₀) := h ▸ trivial
    exact hv hmem
  have hneg₀ : ρ₀ (-1) =
      (if Fintype.card F % 4 = 3 then (-1 : K) else 1) • (1 : Module.End K sub.toSubmodule) := by
    ext v x
    change weilRep hF hcharK ψ (-1) v.val x =
      (if Fintype.card F % 4 = 3 then (-1 : K) else 1) * v.val x
    rw [weilRep_neg_one_apply, v.property x, chiK_neg_one_eq K]
  have hirred : ρ₀.IsIrreducible :=
    { exists_pair_ne := ⟨⊤, ⊥, htop_ne⟩
      eq_bot_or_eq_top := fun σ => by
        by_cases hσ : σ = ⊥
        · exact Or.inl hσ
        · right
          have hge := weilEven_subrep_finrank_ge hF h2K hcharK ψ hneg₀ σ hσ
          exact Subrepresentation.ext <| Submodule.eq_top_of_finrank_eq
            (le_antisymm (Submodule.finrank_le _) (hdim.symm ▸ hge)) }
  have hnt₀ : ∃ g, ρ₀ g ≠ 1 := by
    obtain ⟨g, hg⟩ := weilEven_subrep_nontrivial hF hcharK ψ ⊤ htop_ne
    refine ⟨g, fun h1 => hg ?_⟩
    refine LinearMap.ext fun ⟨v, _⟩ => Subtype.ext ?_
    exact LinearMap.congr_fun h1 v
  let e : sub.toSubmodule ≃ₗ[K] (Fin ((Fintype.card F + 1) / 2) → K) :=
    (Module.finBasisOfFinrankEq K sub.toSubmodule hdim).equivFun
  exact ⟨conjRep ρ₀ e, conjRep_isIrreducible hirred e, conjRep_nontrivial e hnt₀,
    conjRep_eq_smul_one e hneg₀⟩

end WeilRepresentation

/-! ### Part 4. Exact Minimum Irrep Dimension Characterizations -/

section MinIrrepDimensions

/-- Minimal dimension `d` (in `ℕ∞`, `⊤` if none exists) of a nontrivial irreducible
`K`-representation of `SL₂(F)`. -/
@[expose] noncomputable def sl2MinNontrivialIrrepDim (K : Type u) [Field K]
    (F : Type v) [Field F] : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) (Fin d → K),
    ρ.IsIrreducible ∧ ∃ g, ρ g ≠ 1), (d : ℕ∞)

/-- Minimal dimension `d` (in `ℕ∞`, `⊤` if none exists) of a faithful irreducible
`K`-representation of `SL₂(F)`. -/
@[expose] noncomputable def sl2MinFaithfulIrrepDim (K : Type u) [Field K]
    (F : Type v) [Field F] : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) (Fin d → K),
    ρ.IsIrreducible ∧ Function.Injective ρ), (d : ℕ∞)

/-- Minimal dimension `d` (in `ℕ∞`, `⊤` if none exists) of a nontrivial even (`ρ (-1) = 1`,
factoring through `PSL₂(F)`) irreducible `K`-representation of `SL₂(F)`. -/
@[expose] noncomputable def sl2MinEvenNontrivialIrrepDim (K : Type u) [Field K]
    (F : Type v) [Field F] : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) (Fin d → K),
    ρ.IsIrreducible ∧ (∃ g, ρ g ≠ 1) ∧ ρ (-1) = 1), (d : ℕ∞)

private lemma neg_one_smul_ne_one_of_pos {K : Type u} [Field K] (h2K : (2 : K) ≠ 0)
    {d : ℕ} (hd : 0 < d) :
    ((-1 : K) • (1 : Module.End K (Fin d → K))) ≠ 1 := by
  intro h
  let v : Fin d → K := fun _ => 1
  have hv := congrFun (LinearMap.congr_fun h v) ⟨0, hd⟩
  simp only [LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul,
    mul_one, v] at hv
  apply h2K
  have h1 : (1 : K) + 1 = 0 := by linear_combination -hv
  simpa only [one_add_one_eq_two] using h1

/-- **Frobenius Exact Minimal Nontrivial Irrep Dimension of `SL₂(F)`:**
`sl2MinNontrivialIrrepDim K F = (Fintype.card F - 1) / 2` for every finite field `F` of odd
characteristic and every algebraically closed field `K` with `(2 : K) ≠ 0` and
`(ringChar F : K) ≠ 0`. -/
theorem sl2MinNontrivialIrrepDim_eq (K : Type u) [Field K] [IsAlgClosed K]
    (F : Type v) [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (h2K : (2 : K) ≠ 0) (hcharK : (ringChar F : K) ≠ 0) :
    sl2MinNontrivialIrrepDim K F = (((Fintype.card F - 1) / 2 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨ρ, hirred, hnt, _⟩ := exists_sl2_irred_half_sub_one F hF K h2K hcharK
    exact iInf₂_le ((Fintype.card F - 1) / 2) ⟨ρ, hirred, hnt⟩
  · refine le_iInf₂ fun d ⟨σ, _, hσ_nt⟩ => Nat.cast_le.mpr ?_
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      sl2_nontrivial_finrank_ge hF hcharK σ hσ_nt

/-- **Frobenius Exact Minimal Faithful Irrep Dimension of `SL₂(F)`:**
`sl2MinFaithfulIrrepDim K F = (q + 1) / 2` when `q % 4 = 3` and `(q - 1) / 2` when `q % 4 = 1`,
for every finite field `F` of odd characteristic and every algebraically closed field `K` with
`(2 : K) ≠ 0` and `(ringChar F : K) ≠ 0`. -/
theorem sl2MinFaithfulIrrepDim_eq (K : Type u) [Field K] [IsAlgClosed K]
    (F : Type v) [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (h2K : (2 : K) ≠ 0) (hcharK : (ringChar F : K) ≠ 0) :
    sl2MinFaithfulIrrepDim K F =
      ((if Fintype.card F % 4 = 3 then (Fintype.card F + 1) / 2
      else (Fintype.card F - 1) / 2 : ℕ) : ℕ∞) := by
  have hge3 : 3 ≤ Fintype.card F := card_ge_three_of_ringChar_ne_two F hF
  by_cases h3 : Fintype.card F % 4 = 3
  · simp only [h3, ↓reduceIte]
    obtain ⟨ρ, hirred, _, hneg⟩ := exists_sl2_irred_half_add_one F hF K h2K hcharK
    simp only [h3, ↓reduceIte] at hneg
    have hne : ρ (-1) ≠ 1 := by
      rw [hneg]
      exact neg_one_smul_ne_one_of_pos h2K (by omega)
    have hinj : Function.Injective ρ := (sl2_injective_iff_neg_one_ne_one hF ρ).mpr hne
    apply le_antisymm
    · exact iInf₂_le ((Fintype.card F + 1) / 2) ⟨ρ, hirred, hinj⟩
    · refine le_iInf₂ fun d ⟨σ, _, hσ_inj⟩ => Nat.cast_le.mpr ?_
      have hσ_neg : σ (-1) ≠ 1 := (sl2_injective_iff_neg_one_ne_one hF σ).mp hσ_inj
      simpa only [Module.finrank_pi, Fintype.card_fin] using
        sl2_odd_central_finrank_ge_half_add_one h3 hcharK σ hσ_neg
  · simp only [h3, ↓reduceIte]
    obtain ⟨ρ, hirred, _, hneg⟩ := exists_sl2_irred_half_sub_one F hF K h2K hcharK
    simp only [h3, ↓reduceIte] at hneg
    have hne : ρ (-1) ≠ 1 := by
      rw [hneg]
      exact neg_one_smul_ne_one_of_pos h2K (by omega)
    have hinj : Function.Injective ρ := (sl2_injective_iff_neg_one_ne_one hF ρ).mpr hne
    apply le_antisymm
    · exact iInf₂_le ((Fintype.card F - 1) / 2) ⟨ρ, hirred, hinj⟩
    · refine le_iInf₂ fun d ⟨σ, _, hσ_inj⟩ => Nat.cast_le.mpr ?_
      have hσ_neg : σ (-1) ≠ 1 := (sl2_injective_iff_neg_one_ne_one hF σ).mp hσ_inj
      simpa only [Module.finrank_pi, Fintype.card_fin] using
        sl2_nontrivial_finrank_ge hF hcharK σ ⟨-1, hσ_neg⟩

/-- **Frobenius Exact Minimal Even (`PSL₂(F)`) Nontrivial Irrep Dimension:**
`sl2MinEvenNontrivialIrrepDim K F = (q + 1) / 2` when `q % 4 = 1` and `(q - 1) / 2` when
`q % 4 = 3`, for every finite field `F` of odd characteristic and every algebraically closed
field `K` with `(2 : K) ≠ 0` and `(ringChar F : K) ≠ 0`. -/
theorem sl2MinEvenNontrivialIrrepDim_eq (K : Type u) [Field K] [IsAlgClosed K]
    (F : Type v) [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (h2K : (2 : K) ≠ 0) (hcharK : (ringChar F : K) ≠ 0) :
    sl2MinEvenNontrivialIrrepDim K F =
      ((if Fintype.card F % 4 = 1 then (Fintype.card F + 1) / 2
      else (Fintype.card F - 1) / 2 : ℕ) : ℕ∞) := by
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  by_cases h1 : Fintype.card F % 4 = 1
  · simp only [h1, ↓reduceIte]
    have hne3 : Fintype.card F % 4 ≠ 3 := by omega
    obtain ⟨ρ, hirred, hnt, hneg⟩ := exists_sl2_irred_half_add_one F hF K h2K hcharK
    simp only [hne3, ↓reduceIte, one_smul] at hneg
    apply le_antisymm
    · exact iInf₂_le ((Fintype.card F + 1) / 2) ⟨ρ, hirred, hnt, hneg⟩
    · refine le_iInf₂ fun d ⟨σ, _, hσ_nt, hσ_ev⟩ => Nat.cast_le.mpr ?_
      simpa only [Module.finrank_pi, Fintype.card_fin] using
        sl2_even_central_nontrivial_finrank_ge_half_add_one h1 h2K hcharK σ hσ_nt hσ_ev
  · simp only [h1, ↓reduceIte]
    have h3 : Fintype.card F % 4 = 3 := by omega
    obtain ⟨ρ, hirred, hnt, hneg⟩ := exists_sl2_irred_half_sub_one F hF K h2K hcharK
    simp only [h3, ↓reduceIte, one_smul] at hneg
    apply le_antisymm
    · exact iInf₂_le ((Fintype.card F - 1) / 2) ⟨ρ, hirred, hnt, hneg⟩
    · refine le_iInf₂ fun d ⟨σ, _, hσ_nt, _⟩ => Nat.cast_le.mpr ?_
      simpa only [Module.finrank_pi, Fintype.card_fin] using
        sl2_nontrivial_finrank_ge hF hcharK σ hσ_nt

/-- **Frobenius Theorem on `SL₂(𝔽_p)` Minimal Irrep Dimensions (Prime-Field Characteristic-Zero
Form):** for every odd prime `p` and every algebraically closed characteristic-zero field `K`:
* minimal nontrivial irrep dimension is `(p - 1) / 2`,
* minimal faithful irrep dimension is `(p + 1) / 2` if `p % 4 = 3` and `(p - 1) / 2` if
  `p % 4 = 1`,
* minimal nontrivial even (`PSL₂(𝔽_p)`) irrep dimension is `(p + 1) / 2` if `p % 4 = 1` and
  `(p - 1) / 2` if `p % 4 = 3`. -/
theorem frobenius_sl2_zmod_min_irrep_dims (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    sl2MinNontrivialIrrepDim K (ZMod p) = (((p - 1) / 2 : ℕ) : ℕ∞) ∧
    sl2MinFaithfulIrrepDim K (ZMod p) =
      ((if p % 4 = 3 then (p + 1) / 2 else (p - 1) / 2 : ℕ) : ℕ∞) ∧
    sl2MinEvenNontrivialIrrepDim K (ZMod p) =
      ((if p % 4 = 1 then (p + 1) / 2 else (p - 1) / 2 : ℕ) : ℕ∞) := by
  have hrc : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
  have hF : ringChar (ZMod p) ≠ 2 := by rw [hrc]; exact hp
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have hcharK : (ringChar (ZMod p) : K) ≠ 0 := by
    rw [hrc]; exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hcard] using sl2MinNontrivialIrrepDim_eq K (ZMod p) hF h2K hcharK
  · simpa only [hcard] using sl2MinFaithfulIrrepDim_eq K (ZMod p) hF h2K hcharK
  · simpa only [hcard] using sl2MinEvenNontrivialIrrepDim_eq K (ZMod p) hF h2K hcharK

end MinIrrepDimensions

end Cslib.RepresentationTheory
