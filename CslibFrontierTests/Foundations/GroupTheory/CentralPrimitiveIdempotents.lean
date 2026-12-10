/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.GroupTheory.CentralPrimitiveIdempotents
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Foundations.GroupTheory.CentralPrimitiveIdempotents`

Concrete non-vacuity and kernel-checked tests verifying:
1. Rational central primitive idempotent orthogonality, idempotence, primitivity, completeness
   (`e_triv + e_sgn + e_std = 1`), and isotypic dimension decomposition on the non-abelian
   group `S₃ = Equiv.Perm (Fin 3)` (`1² + 1² + 2² = 6`) over `ℚ`, with `decide` witness checks.
2. Concrete checks on `Multiplicative (ZMod 2)` over `ℚ` and `decide` trace checks for the
   4-dimensional standard permutation representation of `S₅ = Equiv.Perm (Fin 5)`.
3. Abstract `[IsAlgClosed k]` instantiation over `AlgebraicClosure ℚ`.
4. Exact `#print axioms` checks (`⊆ {propext, Classical.choice, Quot.sound}`) across every public
   declaration of `CslibFrontier.Foundations.GroupTheory.CentralPrimitiveIdempotents`.
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.GroupTheory.CentralPrimitiveIdempotents

open scoped MonoidAlgebra BigOperators
open Cslib.GroupTheory Representation Module

/-! ### Part 1: Concrete rational representations of `S_n` and `S_3` (`decide` + `k[G]`) -/

/-- Standard `n`-dimensional reduced permutation representation matrix of `S_{n+1}` over `R`
in the root basis `e_j - e_n` (`0 ≤ j < n`). -/
private def stdPermMatrix (n : ℕ) {R : Type*} [CommRing R] :
    Equiv.Perm (Fin (n + 1)) →* Matrix (Fin n) (Fin n) R where
  toFun σ := Matrix.of fun i j =>
    (if σ j.castSucc = i.castSucc then (1 : R) else 0) -
      (if σ (Fin.last n) = i.castSucc then (1 : R) else 0)
  map_one' := by
    ext i j
    simp only [Equiv.Perm.one_apply, Matrix.of_apply, Matrix.one_apply]
    have hlast : Fin.last n ≠ i.castSucc := Fin.ne_of_gt (Fin.is_lt i)
    simp only [hlast, ↓reduceIte, sub_zero]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
    · have h1 : j.castSucc ≠ i.castSucc := fun h => hij (Fin.castSucc_inj.mp h).symm
      simp only [hij, h1, ↓reduceIte]
  map_mul' σ τ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.mul_apply]
    have hstep : ∀ x : Fin (n + 1),
        ∑ k : Fin n,
          ((if σ k.castSucc = i.castSucc then (1 : R) else 0) -
            (if σ (Fin.last n) = i.castSucc then (1 : R) else 0)) *
          (if x = k.castSucc then (1 : R) else 0) =
        (if σ x = i.castSucc then (1 : R) else 0) -
          (if σ (Fin.last n) = i.castSucc then (1 : R) else 0) := by
      intro x
      induction x using Fin.lastCases with
      | last =>
        have hzero : ∀ k : Fin n, Fin.last n ≠ k.castSucc := fun k =>
          Fin.ne_of_gt (Fin.is_lt k)
        simp only [hzero, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_self]
      | cast k₀ =>
        rw [Finset.sum_eq_single k₀]
        · simp only [↓reduceIte, mul_one]
        · intro k _ hk
          have hne : k₀.castSucc ≠ k.castSucc := fun h => hk (Fin.castSucc_inj.mp h).symm
          simp only [hne, ↓reduceIte, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    simp_rw [mul_sub, Finset.sum_sub_distrib, hstep]
    exact (sub_sub_sub_cancel_right _ _ _).symm

/-- Trivial 1D matrix representation `G →* Matrix (Fin 1) (Fin 1) ℚ`. -/
private def trivMatrix (G : Type*) [Group G] : G →* Matrix (Fin 1) (Fin 1) ℚ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (one_mul 1).symm

/-- Sign 1D matrix representation `Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℚ`. -/
private def sgn3Matrix : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℚ where
  toFun σ := (Equiv.Perm.sign σ : ℚ) • 1
  map_one' := by simp only [map_one, Units.val_one, Int.cast_one, one_smul]
  map_mul' σ τ := by
    simp only [map_mul, Units.val_mul, Int.cast_mul, smul_mul_smul_comm, mul_one]

private abbrev S3 : Type := Equiv.Perm (Fin 3)

private def s3Mat (i : Fin 3) : Σ d : ℕ, S3 →* Matrix (Fin d) (Fin d) ℚ :=
  match i with
  | 0 => ⟨1, trivMatrix S3⟩
  | 1 => ⟨1, sgn3Matrix⟩
  | 2 => ⟨2, stdPermMatrix 2⟩

private noncomputable def s3Rep (i : Fin 3) : Representation ℚ S3 (Fin (s3Mat i).1 → ℚ) :=
  matrixRep (s3Mat i).2

private def s3Elts : List S3 :=
  [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]

private theorem s3_sum_eq {α : Type*} [AddCommMonoid α] (f : S3 → α) :
    ∑ g : S3, f g =
      f 1 + f (Equiv.swap 0 1) + f (Equiv.swap 0 2) + f (Equiv.swap 1 2) +
        f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1) := by
  have hnodup : s3Elts.Nodup := by decide
  have huniv : s3Elts.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hnodup, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [← huniv, List.sum_toFinset _ hnodup]
  simp only [s3Elts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

private theorem sgn3Matrix_trace (g : S3) :
    (sgn3Matrix g).trace = (Equiv.Perm.sign g : ℚ) := by
  simp only [sgn3Matrix, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, Nat.cast_one, mul_one]

private theorem stdPermMatrix_int_cast {n : ℕ} (g : Equiv.Perm (Fin (n + 1))) :
    ((stdPermMatrix n (R := ℤ) g).trace : ℚ) = (stdPermMatrix n (R := ℚ) g).trace := by
  simp only [stdPermMatrix, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace, Matrix.diag_apply,
    Matrix.of_apply, Int.cast_sum, Int.cast_sub, apply_ite (Int.cast : ℤ → ℚ), Int.cast_one,
    Int.cast_zero]

private theorem s3Mat_trace_eval (i : Fin 3) :
    (fun g : S3 => ((s3Mat i).2 g).trace) 1 = (match i with | 0 => 1 | 1 => 1 | 2 => 2) ∧
    (fun g : S3 => ((s3Mat i).2 g).trace) (Equiv.swap 0 1) =
      (match i with | 0 => 1 | 1 => -1 | 2 => 0) ∧
    (fun g : S3 => ((s3Mat i).2 g).trace) (Equiv.swap 0 2) =
      (match i with | 0 => 1 | 1 => -1 | 2 => 0) ∧
    (fun g : S3 => ((s3Mat i).2 g).trace) (Equiv.swap 1 2) =
      (match i with | 0 => 1 | 1 => -1 | 2 => 0) ∧
    (fun g : S3 => ((s3Mat i).2 g).trace) (Equiv.swap 0 1 * Equiv.swap 1 2) =
      (match i with | 0 => 1 | 1 => 1 | 2 => -1) ∧
    (fun g : S3 => ((s3Mat i).2 g).trace) (Equiv.swap 1 2 * Equiv.swap 0 1) =
      (match i with | 0 => 1 | 1 => 1 | 2 => -1) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · change (trivMatrix S3 1).trace = 1 ∧ (trivMatrix S3 (Equiv.swap 0 1)).trace = 1 ∧
      (trivMatrix S3 (Equiv.swap 0 2)).trace = 1 ∧ (trivMatrix S3 (Equiv.swap 1 2)).trace = 1 ∧
      (trivMatrix S3 (Equiv.swap 0 1 * Equiv.swap 1 2)).trace = 1 ∧
      (trivMatrix S3 (Equiv.swap 1 2 * Equiv.swap 0 1)).trace = 1
    simp only [trivMatrix, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_one, and_self]
  · change (sgn3Matrix 1).trace = 1 ∧ (sgn3Matrix (Equiv.swap 0 1)).trace = -1 ∧
      (sgn3Matrix (Equiv.swap 0 2)).trace = -1 ∧ (sgn3Matrix (Equiv.swap 1 2)).trace = -1 ∧
      (sgn3Matrix (Equiv.swap 0 1 * Equiv.swap 1 2)).trace = 1 ∧
      (sgn3Matrix (Equiv.swap 1 2 * Equiv.swap 0 1)).trace = 1
    simp only [sgn3Matrix_trace]
    simp only [map_one, map_mul, Equiv.Perm.sign_swap h01,
      Equiv.Perm.sign_swap h02, Equiv.Perm.sign_swap h12]
    norm_num
  · change (stdPermMatrix 2 (R := ℚ) 1).trace = 2 ∧
      (stdPermMatrix 2 (R := ℚ) (Equiv.swap 0 1)).trace = 0 ∧
      (stdPermMatrix 2 (R := ℚ) (Equiv.swap 0 2)).trace = 0 ∧
      (stdPermMatrix 2 (R := ℚ) (Equiv.swap 1 2)).trace = 0 ∧
      (stdPermMatrix 2 (R := ℚ) (Equiv.swap 0 1 * Equiv.swap 1 2)).trace = -1 ∧
      (stdPermMatrix 2 (R := ℚ) (Equiv.swap 1 2 * Equiv.swap 0 1)).trace = -1
    have t1 : (stdPermMatrix 2 (R := ℤ) 1).trace = 2 := by decide
    have t2 : (stdPermMatrix 2 (R := ℤ) (Equiv.swap 0 1)).trace = 0 := by decide
    have t3 : (stdPermMatrix 2 (R := ℤ) (Equiv.swap 0 2)).trace = 0 := by decide
    have t4 : (stdPermMatrix 2 (R := ℤ) (Equiv.swap 1 2)).trace = 0 := by decide
    have t5 : (stdPermMatrix 2 (R := ℤ) (Equiv.swap 0 1 * Equiv.swap 1 2)).trace = -1 := by decide
    have t6 : (stdPermMatrix 2 (R := ℤ) (Equiv.swap 1 2 * Equiv.swap 0 1)).trace = -1 := by decide
    simp only [← stdPermMatrix_int_cast, t1, t2, t3, t4, t5, t6]
    norm_num
  · omega

private theorem s3Rep_finrank_intertwining (i j : Fin 3) :
    Module.finrank ℚ (IntertwiningMap (s3Rep i) (s3Rep j)) = if i = j then 1 else 0 := by
  have : Invertible (Nat.card S3 : ℚ) := invertibleOfNonzero (by
    rw [← Fintype.card_eq_nat_card, Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial])
  have hcard := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (s3Rep i) (s3Rep j)
  have hnat : (Nat.card S3 : ℚ) = 6 := by
    rw [← Fintype.card_eq_nat_card, Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial]
  have htr : ∀ g : S3, (s3Rep j).character g = ((s3Mat j).2 g).trace := fun g =>
    matrixRep_character (s3Mat j).2 g
  have htr' : ∀ g : S3, (s3Rep i).character g⁻¹ = ((s3Mat i).2 g⁻¹).trace := fun g =>
    matrixRep_character (s3Mat i).2 g⁻¹
  simp_rw [htr, htr', hnat] at hcard
  have hinv_c1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ =
      Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  have hinv_c2 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)⁻¹ =
      Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
  have hinv_s01 : (Equiv.swap (0 : Fin 3) 1)⁻¹ = Equiv.swap 0 1 := by decide
  have hinv_s02 : (Equiv.swap (0 : Fin 3) 2)⁻¹ = Equiv.swap 0 2 := by decide
  have hinv_s12 : (Equiv.swap (1 : Fin 3) 2)⁻¹ = Equiv.swap 1 2 := by decide
  rcases s3Mat_trace_eval i with ⟨hi1, hi2, hi3, hi4, hi5, hi6⟩
  rcases s3Mat_trace_eval j with ⟨hj1, hj2, hj3, hj4, hj5, hj6⟩
  have hsum : (6 : ℚ)⁻¹ * ∑ g : S3, ((s3Mat j).2 g).trace * ((s3Mat i).2 g⁻¹).trace =
      ((if i = j then 1 else 0 : ℕ) : ℚ) := by
    rw [s3_sum_eq]
    simp only [inv_one, hinv_s01, hinv_s02, hinv_s12, hinv_c1, hinv_c2]
    fin_cases i <;> fin_cases j <;>
      · simp only [hi1, hi2, hi3, hi4, hi5, hi6, hj1, hj2, hj3, hj4, hj5, hj6]
        norm_num
  exact Nat.cast_injective (hcard.symm.trans hsum)

/-- Full non-vacuous instantiation on the non-abelian group `S₃ = Equiv.Perm (Fin 3)` over `ℚ`:
centrality, non-vanishing, idempotence, pairwise orthogonality, central primitivity, completeness
`e₀ + e₁ + e₂ = 1`, convolution decoupling, character convolution orthogonality, and isotypic
dimension decomposition. -/
example :
    (∀ i : Fin 3, centralIdempotent (s3Rep i) ∈ Subalgebra.center ℚ (MonoidAlgebra ℚ S3)) ∧
    (∀ i : Fin 3, centralIdempotent (s3Rep i) ≠ 0) ∧
    (∀ i j : Fin 3, centralIdempotent (s3Rep i) * centralIdempotent (s3Rep j) =
      if i = j then centralIdempotent (s3Rep i) else 0) ∧
    (∀ (i : Fin 3) {a b : MonoidAlgebra ℚ S3},
      a ∈ Subalgebra.center ℚ (MonoidAlgebra ℚ S3) →
      b ∈ Subalgebra.center ℚ (MonoidAlgebra ℚ S3) →
      a * a = a → b * b = b → a * b = 0 → centralIdempotent (s3Rep i) = a + b →
      a = 0 ∨ b = 0) ∧
    (∑ i : Fin 3, centralIdempotent (s3Rep i) = 1) ∧
    (∀ a b : MonoidAlgebra ℚ S3,
      (a * centralIdempotent (s3Rep 1)) * (b * centralIdempotent (s3Rep 2)) = 0) ∧
    (∀ z : S3,
      (Fintype.card S3 : ℚ)⁻¹ *
        ∑ x : S3, (s3Rep 1).character x⁻¹ * (s3Rep 2).character (z⁻¹ * x) = 0) ∧
    (Module.finrank ℚ (LinearMap.range ((s3Rep 2).asAlgebraHom (centralIdempotent (s3Rep 2)))) =
      2) ∧
    (Module.finrank ℚ (Fin 2 → ℚ) =
      ∑ i : Fin 3, Module.finrank ℚ (Fin (s3Mat i).1 → ℚ) *
        Module.finrank ℚ (IntertwiningMap (s3Rep i) (s3Rep 2))) := by
  have : Invertible (Nat.card S3 : ℚ) := invertibleOfNonzero (by
    rw [← Fintype.card_eq_nat_card, Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial])
  have h_end : ∀ i : Fin 3, Module.finrank ℚ (IntertwiningMap (s3Rep i) (s3Rep i)) = 1 :=
    fun i => by simpa only [↓reduceIte] using s3Rep_finrank_intertwining i i
  have h_hom : ∀ i j : Fin 3, i ≠ j →
      Module.finrank ℚ (IntertwiningMap (s3Rep i) (s3Rep j)) = 0 := fun i j hij => by
    simpa only [hij, ↓reduceIte] using s3Rep_finrank_intertwining i j
  have hdim_ne : ∀ i : Fin 3, (Module.finrank ℚ (Fin (s3Mat i).1 → ℚ) : ℚ) ≠ 0 := by
    intro i
    rw [Module.finrank_fin_fun]
    fin_cases i <;> decide
  have hcard_ne : (Fintype.card S3 : ℚ) ≠ 0 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial]
  have hsum_sq : ∑ i : Fin 3, Module.finrank ℚ (Fin (s3Mat i).1 → ℚ) ^ 2 = Fintype.card S3 := by
    simp_rw [Module.finrank_fin_fun]
    simp only [Fin.sum_univ_three, s3Mat]
    rw [Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial]
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine ⟨fun i => centralIdempotent_mem_center (s3Rep i),
    fun i => centralIdempotent_ne_zero (s3Rep i) (hdim_ne i) hcard_ne,
    fun i j => ?_,
    fun i _ _ ha hb ha2 hb2 hab hsum =>
      centralIdempotent_primitive_of_finrank (s3Rep i) (h_end i) (hdim_ne i)
        ha hb ha2 hb2 hab hsum,
    sum_centralIdempotent_eq_one s3Rep h_end h_hom hsum_sq,
    fun a b => mul_centralIdempotent_decoupling_of_finrank (s3Rep 1) (s3Rep 2)
      (h_end 2) (h_hom 1 2 h12) (hdim_ne 2) a b,
    fun z => sum_char_inv_mul_char_eq_zero_of_finrank (s3Rep 1) (s3Rep 2)
      (h_end 2) (h_hom 1 2 h12) (hdim_ne 1) (hdim_ne 2) z,
    ?_,
    finrank_eq_sum_mul_finrank_intertwiningMap s3Rep (s3Rep 2) h_end h_hom hsum_sq⟩
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact centralIdempotent_mul_self_of_finrank (s3Rep i) (h_end i) (hdim_ne i)
    · simp only [hij, ↓reduceIte]
      exact centralIdempotent_mul_eq_zero_of_finrank (s3Rep i) (s3Rep j)
        (h_end j) (h_hom i j hij) (hdim_ne j)
  · rw [finrank_range_asAlgebraHom_centralIdempotent (s3Rep 2) (s3Rep 2) (h_end 2), h_end 2,
      mul_one, Module.finrank_fin_fun]
    rfl

/-- Concrete non-vacuity check on `Multiplicative (ZMod 2)` over `ℚ`. -/
example :
    let G := Multiplicative (ZMod 2)
    let sign2 : G →* Matrix (Fin 1) (Fin 1) ℚ :=
      { toFun := fun g => if (Multiplicative.toAdd g : ZMod 2) = 0 then 1 else -1
        map_one' := by simp only [toAdd_one, ↓reduceIte]
        map_mul' := fun x y => by
          have hdich : ∀ z : G, z = 1 ∨ z = Multiplicative.ofAdd (1 : ZMod 2) := by
            intro z; revert z; decide
          rcases hdich x with rfl | rfl <;> rcases hdich y with rfl | rfl
          · simp only [mul_one, toAdd_one, ↓reduceIte]
          · simp only [one_mul, toAdd_one, ↓reduceIte]
          · simp only [mul_one, toAdd_one, ↓reduceIte]
          · have h2 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2) *
                Multiplicative.ofAdd (1 : ZMod 2)) : ZMod 2) = 0 := by decide
            have h1 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) : ZMod 2) ≠ 0 := by
              decide
            simp only [h2, h1, ↓reduceIte, mul_neg, neg_neg, mul_one] }
    matrixCentralIdempotentFun (trivMatrix G) 1 = 1 / 2 ∧
    matrixCentralIdempotentFun sign2 (Multiplicative.ofAdd (1 : ZMod 2)) = -1 / 2 ∧
    (∑ x : G,
      matrixCentralIdempotentFun (trivMatrix G) x *
        matrixCentralIdempotentFun sign2 (x⁻¹ * 1) = 0) := by
  intro G sign2
  have hcard : Fintype.card G = 2 := by
    rw [Fintype.card_congr (Multiplicative.toAdd : G ≃ ZMod 2), ZMod.card]
  refine ⟨?_, ?_, ?_⟩
  · simp only [matrixCentralIdempotentFun, hcard, trivMatrix, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.trace_one, Fintype.card_fin]
    norm_num
  · have h1 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ : ZMod 2) ≠ 0 := by
      decide
    simp only [matrixCentralIdempotentFun, hcard, sign2, MonoidHom.coe_mk, OneHom.coe_mk,
      h1, ↓reduceIte, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin]
    norm_num
  · rw [← Equiv.sum_comp (Multiplicative.ofAdd : ZMod 2 ≃ G) (fun x : G =>
      matrixCentralIdempotentFun (trivMatrix G) x *
        matrixCentralIdempotentFun sign2 (x⁻¹ * 1))]
    change ∑ a : Fin 2,
      matrixCentralIdempotentFun (trivMatrix G) (Multiplicative.ofAdd (a : ZMod 2)) *
        matrixCentralIdempotentFun sign2
          (((Multiplicative.ofAdd (a : ZMod 2) : G)⁻¹) * (1 : G)) = 0
    rw [Fin.sum_univ_two]
    have h0 : (Multiplicative.toAdd ((((Multiplicative.ofAdd ((0 : Fin 2) : ZMod 2) : G)⁻¹) *
        (1 : G))⁻¹) : ZMod 2) = 0 := by decide
    have h1 : (Multiplicative.toAdd ((((Multiplicative.ofAdd ((1 : Fin 2) : ZMod 2) : G)⁻¹) *
        (1 : G))⁻¹) : ZMod 2) ≠ 0 := by decide
    simp only [matrixCentralIdempotentFun, hcard, trivMatrix, sign2, MonoidHom.coe_mk,
      OneHom.coe_mk, h0, h1, ↓reduceIte, Matrix.trace_one, Matrix.trace_neg, Fintype.card_fin]
    norm_num

/-- Concrete `decide` trace and rational central-idempotent coefficient check on
`S₅ = Equiv.Perm (Fin 5)`. -/
example :
    let σ5 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
    (stdPermMatrix 4 (R := ℤ) (1 : Equiv.Perm (Fin 5))).trace = 4 ∧
    (stdPermMatrix 4 (R := ℤ) σ5).trace = -1 ∧
    ((4 : ℚ) * (Fintype.card (Equiv.Perm (Fin 5)) : ℚ)⁻¹ *
      (stdPermMatrix 4 (R := ℚ) σ5⁻¹).trace = -1 / 30) := by
  intro σ5
  have ht1 : (stdPermMatrix 4 (R := ℤ) (1 : Equiv.Perm (Fin 5))).trace = 4 := by decide
  have ht2 : (stdPermMatrix 4 (R := ℤ) σ5).trace = -1 := by decide
  have ht3 : (stdPermMatrix 4 (R := ℤ) σ5⁻¹).trace = -1 := by decide
  refine ⟨ht1, ht2, ?_⟩
  rw [← stdPermMatrix_int_cast, ht3, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

/-! ### Part 2: Abstract `[IsAlgClosed k]` instantiation over `AlgebraicClosure ℚ` -/

example :
    let K := AlgebraicClosure ℚ
    let ρ : Representation K Unit (Fin 1 → K) := Representation.trivial K Unit (Fin 1 → K)
    have : IsIrreducible ρ := by
      refine { exists_pair_ne := ⟨⊥, ⊤, fun h => zero_ne_one (by
        have hm : (fun _ : Fin 1 => (1 : K)) ∈ (⊥ : Subrepresentation ρ).toSubmodule := by
          rw [h]; trivial
        have hm0 := congrFun ((Submodule.mem_bot K).mp hm) 0
        simp only [Pi.zero_apply] at hm0
        exact hm0.symm)⟩, eq_bot_or_eq_top := fun W => ?_ }
      by_cases hbot : W.toSubmodule = ⊥
      · exact Or.inl (Subrepresentation.toSubmodule_injective hbot)
      · right
        obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W.toSubmodule).mp hbot
        have hv1 : v 0 ≠ 0 := fun h0 => hv0 (funext fun i => by
          have : i = 0 := Subsingleton.elim i 0; rw [this]; exact h0)
        refine Subrepresentation.toSubmodule_injective (top_unique fun w _ => ?_)
        have hw : w = (w 0 * (v 0)⁻¹) • v := funext fun i => by
          have hi : i = 0 := Subsingleton.elim i 0
          rw [hi, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv1, mul_one]
        rw [hw]
        exact W.toSubmodule.smul_mem _ hvW
    centralIdempotent ρ * centralIdempotent ρ = centralIdempotent ρ ∧
    centralIdempotent ρ ≠ 0 := by
  intro K ρ hirr
  have : Invertible (Nat.card Unit : K) := invertibleOfNonzero (by norm_num)
  have : NeZero (Module.finrank K (Fin 1 → K) : K) := ⟨by rw [Module.finrank_fin_fun]; norm_num⟩
  refine ⟨centralIdempotent_mul_self ρ, centralIdempotent_ne_zero ρ (NeZero.ne _) (by norm_num)⟩

/-! ### Part 3: Standard Axiom Audits (`⊆ {propext, Classical.choice, Quot.sound}`) -/

/--
info: 'Cslib.GroupTheory.centralIdempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.centralIdempotent

/--
info: 'Cslib.GroupTheory.matrixRep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.matrixRep

/--
info: 'Cslib.GroupTheory.matrixCentralIdempotentFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.matrixCentralIdempotentFun

/--
info: 'Cslib.GroupTheory.mem_center_of_conjInvariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.mem_center_of_conjInvariant

/--
info: 'Cslib.GroupTheory.centralIdempotent_mem_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.centralIdempotent_mem_center

/--
info: 'Cslib.GroupTheory.centralIdempotent_mul_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.centralIdempotent_mul_comm

/--
info: 'Cslib.GroupTheory.coeff_mul_centralIdempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.coeff_mul_centralIdempotent

/--
info: 'Cslib.GroupTheory.asAlgebraHom_centralIdempotent_eq_zero_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.asAlgebraHom_centralIdempotent_eq_zero_of_finrank

/--
info: 'Cslib.GroupTheory.asAlgebraHom_centralIdempotent_eq_one_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.asAlgebraHom_centralIdempotent_eq_one_of_finrank

/--
info: 'Cslib.GroupTheory.asAlgebraHom_centralIdempotent_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.asAlgebraHom_centralIdempotent_eq_zero

/--
info: 'Cslib.GroupTheory.asAlgebraHom_centralIdempotent_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.asAlgebraHom_centralIdempotent_eq_one

/--
info: 'Cslib.GroupTheory.centralIdempotent_mul_self_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.centralIdempotent_mul_self_of_finrank

/--
info: 'Cslib.GroupTheory.centralIdempotent_mul_eq_zero_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.centralIdempotent_mul_eq_zero_of_finrank

/--
info: 'Cslib.GroupTheory.centralIdempotent_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.centralIdempotent_mul_self

/--
info: 'Cslib.GroupTheory.centralIdempotent_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.centralIdempotent_mul_eq_zero

/--
info: 'Cslib.GroupTheory.centralIdempotent_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.centralIdempotent_ne_zero

/--
info: 'Cslib.GroupTheory.centralIdempotent_primitive_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.centralIdempotent_primitive_of_finrank

/--
info: 'Cslib.GroupTheory.centralIdempotent_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.centralIdempotent_primitive

/--
info: 'Cslib.GroupTheory.sum_char_inv_mul_char_eq_zero_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.sum_char_inv_mul_char_eq_zero_of_finrank

/--
info: 'Cslib.GroupTheory.sum_char_inv_mul_char_self_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.sum_char_inv_mul_char_self_of_finrank

/--
info: 'Cslib.GroupTheory.sum_centralIdempotent_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.sum_centralIdempotent_eq_one

/--
info: 'Cslib.GroupTheory.eq_sum_mul_centralIdempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.eq_sum_mul_centralIdempotent

/--
info: 'Cslib.GroupTheory.finrank_range_asAlgebraHom_centralIdempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.finrank_range_asAlgebraHom_centralIdempotent

/--
info: 'Cslib.GroupTheory.finrank_eq_sum_mul_finrank_intertwiningMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.finrank_eq_sum_mul_finrank_intertwiningMap

/--
info: 'Cslib.GroupTheory.matrixRep_character' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.matrixRep_character

/--
info: 'Cslib.GroupTheory.coeff_sum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.coeff_sum_single

/--
info: 'Cslib.GroupTheory.centralIdempotent_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.centralIdempotent_coeff

/--
info: 'Cslib.GroupTheory.centralIdempotent_coeff_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.centralIdempotent_coeff_one

/--
info: 'Cslib.GroupTheory.centralIdempotent_matrixRep_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.centralIdempotent_matrixRep_coeff

/--
info: 'Cslib.GroupTheory.centralIdempotent_eq_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.centralIdempotent_eq_of_equiv

/--
info: 'Cslib.GroupTheory.coeff_mul_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.coeff_mul_eq_sum

/--
info: 'Cslib.GroupTheory.coeff_centralIdempotent_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.coeff_centralIdempotent_mul

/--
info: 'Cslib.GroupTheory.trace_asAlgebraHom_centralIdempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.trace_asAlgebraHom_centralIdempotent

/--
info: 'Cslib.GroupTheory.asAlgebraHomIntertwining' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.asAlgebraHomIntertwining

/--
info: 'Cslib.GroupTheory.asAlgebraHomIntertwining_toLinearMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.asAlgebraHomIntertwining_toLinearMap

/--
info: 'Cslib.GroupTheory.sum_char_inv_mul_char_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.sum_char_inv_mul_char_eq_zero

/--
info: 'Cslib.GroupTheory.sum_char_inv_mul_char_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.sum_char_inv_mul_char_self

/--
info: 'Cslib.GroupTheory.mul_centralIdempotent_decoupling_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.GroupTheory.mul_centralIdempotent_decoupling_of_finrank

end CslibFrontierTests.Foundations.GroupTheory.CentralPrimitiveIdempotents
