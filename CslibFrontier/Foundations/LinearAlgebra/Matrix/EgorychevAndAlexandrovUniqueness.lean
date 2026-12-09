/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.GurvitsMixedDiscriminant
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# London Subpermanents, Egorychev–Falikman Van der Waerden Uniqueness, and Alexandrov Rigidity

Extends `CslibFrontier.Foundations.Combinatorics.VanDerWaerdenSchrijver` and
`CslibFrontier.Foundations.Combinatorics.GurvitsMixedDiscriminant` with the classical equality and
minimizer characterizations for permanents and mixed discriminants.

## Main results

1. **Alexandrov's (1938) positive-definite mixed-discriminant equality rigidity**
   (`Matrix.mixedDiscriminant_alexandrov_fenchel_eq_iff`): for positive-definite
   `Q₀, …, Q_{m-1}, B` and symmetric `A`,
   `D(Q, A, A) * D(Q, B, B) = D(Q, A, B) ^ 2 ↔ ∃ t : ℝ, A = t • B`.
2. **Egorychev's positive-column permanent Alexandrov–Fenchel equality characterization**
   (`Matrix.permanent_alexandrov_fenchel_eq_iff`) [Egorychev1981]: specialization of Alexandrov
   rigidity to diagonal matrices.
3. **London's (1971) minimizer subpermanent theorem** (`Matrix.london_permanent_le_subpermanent`):
   every permanent minimizer `A ∈ doublyStochastic ℝ (Fin (n + 1))` satisfies
   `A.permanent ≤ (A.submatrix i.succAbove j.succAbove).permanent` for all `i, j`, with equality
   whenever `0 < A i j`, proved via first-order KKT optimality, Farkas LP duality
   (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`), and full indecomposability of
   minimizers.
4. **Egorychev's (1981) exact van der Waerden uniqueness**
   (`Matrix.permanent_eq_factorial_div_pow_iff` and
   `Matrix.permanent_eq_factorial_div_pow_of_fintype_iff`) [Egorychev1981], sharpening the
   Egorychev–Falikman lower bound [Falikman1981]: for every doubly stochastic matrix `A`,
   `A.permanent = n! / n ^ n ↔ A = J_n / n`.

## References

* A. D. Alexandrov, *To the theory of mixed volumes of convex bodies IV: Mixed discriminants and
  mixed volumes*, Mat. Sb., 1938.
* D. London, *Some notes on the van der Waerden conjecture*, Linear Algebra Appl. 4 (1971),
  155–160.
* [G. P. Egorychev, *The solution of van der Waerden's problem for permanents*][Egorychev1981].
* [D. I. Falikman, *Proof of the van der Waerden conjecture regarding the permanent of a doubly
  stochastic matrix*][Falikman1981].
-/

public section

namespace Matrix

open Finset
open scoped BigOperators

/-! ### Part 1: Mixed-discriminant multilinearity, principal minors, and Alexandrov rigidity -/

/-- Assembles an `(m + 2)`-tuple `(Q 0, …, Q (m - 1), A, B)` of matrices or vectors. -/
@[expose] def appendPair {α : Type*} {m : ℕ} (Q : Fin m → α) (A B : α) : Fin (m + 2) → α :=
  fun j =>
    if hj : j.val < m then Q ⟨j.val, hj⟩
    else if j.val = m then A
    else B

private theorem appendPair_eq_snoc {α : Type*} {m : ℕ} (Q : Fin m → α) (A B : α) :
    appendPair Q A B = Fin.snoc (Fin.snoc Q A) B := by
  ext j
  refine Fin.lastCases ?_ (fun j' => Fin.lastCases ?_ (fun i => ?_) j') j
  · simp [appendPair]
  · simp [appendPair]
  · simp [appendPair, i.isLt]

private theorem factorial_div_pow_le_permanent_fin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (n.factorial : ℝ) / (n : ℝ) ^ n ≤ A.permanent := by
  simpa only [Fintype.card_fin] using factorial_div_pow_le_permanent hA

private theorem permanent_uniformDoublyStochastic (n : ℕ) :
    (Matrix.of fun _ _ : Fin n => 1 / (n : ℝ)).permanent =
      (n.factorial : ℝ) / (n : ℝ) ^ n := by
  simpa only [Fintype.card_fin, one_div] using permanent_uniform_eq_factorial_div_pow (Fin n)

private theorem uniformDoublyStochastic_mem {n : ℕ} (hn : 0 < n) :
    Matrix.of (fun _ _ : Fin n => (1 : ℝ) / (n : ℝ)) ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n), fun _ => ?_, fun _ => ?_⟩ <;>
    simp only [Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      one_div, mul_inv_cancel₀ hn_ne]

private theorem mixedDiscriminant_update_add_smul {R : Type*} [CommRing R] {n : ℕ}
    (Q : Fin n → Matrix (Fin n) (Fin n) R) (j₀ : Fin n)
    (X Y : Matrix (Fin n) (Fin n) R) (t : R) :
    mixedDiscriminant (Function.update Q j₀ (X + t • Y)) =
      mixedDiscriminant (Function.update Q j₀ X) +
        t * mixedDiscriminant (Function.update Q j₀ Y) := by
  simp only [mixedDiscriminant_eq_sum_perm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  set k₀ : Fin n := σ.symm j₀
  set M₀ : Matrix (Fin n) (Fin n) R := Matrix.of fun i k : Fin n => Q (σ k) i k
  have hupd : ∀ Z : Matrix (Fin n) (Fin n) R,
      (Matrix.of fun i k : Fin n => Function.update Q j₀ Z (σ k) i k) =
        M₀.updateCol k₀ (fun i => Z i k₀) := by
    intro Z
    ext i k
    simp only [Matrix.of_apply, Matrix.updateCol_apply]
    by_cases hk : k = k₀
    · subst hk
      simp only [↓reduceIte, k₀, Equiv.apply_symm_apply, Function.update_self]
    · have hσk : σ k ≠ j₀ := fun h => hk (σ.injective (h.trans (σ.apply_symm_apply j₀).symm))
      rw [ite_eq_right hk, Function.update_of_ne hσk]
      rfl
  rw [hupd (X + t • Y), hupd X, hupd Y]
  have hcol_eq : (fun i : Fin n => (X + t • Y) i k₀) =
      (fun i : Fin n => X i k₀) + t • (fun i : Fin n => Y i k₀) := rfl
  rw [hcol_eq, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]

private theorem mixedDiscriminant_update_smul {R : Type*} [CommRing R] {n : ℕ}
    (Q : Fin n → Matrix (Fin n) (Fin n) R) (j₀ : Fin n)
    (X : Matrix (Fin n) (Fin n) R) (t : R) :
    mixedDiscriminant (Function.update Q j₀ (t • X)) =
      t * mixedDiscriminant (Function.update Q j₀ X) := by
  have h := mixedDiscriminant_update_add_smul Q j₀ 0 X t
  rw [zero_add] at h
  have h0 : mixedDiscriminant (Function.update Q j₀ (0 : Matrix (Fin n) (Fin n) R)) = 0 := by
    rw [mixedDiscriminant_eq_sum_perm]
    refine Finset.sum_eq_zero fun σ _ => ?_
    refine Matrix.det_eq_zero_of_column_eq_zero (σ.symm j₀) fun i => ?_
    simp only [Matrix.of_apply, Equiv.apply_symm_apply, Function.update_self, Matrix.zero_apply]
  rw [h0, zero_add] at h
  exact h

private theorem mixedDiscriminant_update_sum {R : Type*} [CommRing R] {n : ℕ} {ι : Type*}
    (Q : Fin n → Matrix (Fin n) (Fin n) R) (j₀ : Fin n)
    (s : Finset ι) (F : ι → Matrix (Fin n) (Fin n) R) :
    mixedDiscriminant (Function.update Q j₀ (∑ a ∈ s, F a)) =
      ∑ a ∈ s, mixedDiscriminant (Function.update Q j₀ (F a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h := mixedDiscriminant_update_smul Q j₀ 0 0
    simpa only [zero_smul, zero_mul] using h
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h := mixedDiscriminant_update_add_smul Q j₀ (F a) (∑ b ∈ s, F b) 1
    rw [one_smul, one_mul, ih] at h
    exact h

private theorem appendPair_update_left {α : Type*} {m : ℕ} (Q : Fin m → α) (A B C : α) :
    Function.update (appendPair Q A B) ⟨m, by omega⟩ C = appendPair Q C B := by
  ext j
  by_cases hj : j = ⟨m, by omega⟩
  · subst hj
    simp only [Function.update_self, appendPair, lt_irrefl, ↓reduceDIte, ↓reduceIte]
  · rw [Function.update_of_ne hj]
    have hne : j.val ≠ m := fun h => hj (Fin.ext h)
    simp only [appendPair]
    split_ifs <;> rfl

private theorem mixedDiscriminant_appendPair_comm {R : Type*} [CommRing R] {m : ℕ}
    (Q : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (A B : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    mixedDiscriminant (appendPair Q B A) = mixedDiscriminant (appendPair Q A B) := by
  set j₀ : Fin (m + 2) := ⟨m, by omega⟩
  set j₁ : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hcomp : appendPair Q B A = appendPair Q A B ∘ Equiv.swap j₀ j₁ := by
    funext j
    simp only [Function.comp_apply, appendPair]
    by_cases hj0 : j = j₀
    · subst hj0
      rw [Equiv.swap_apply_left]
      have h1 : ¬ (m + 1 < m) := by omega
      have h2 : m + 1 ≠ m := by omega
      simp only [j₀, j₁, lt_irrefl, h1, h2, ↓reduceDIte, ↓reduceIte]
    · by_cases hj1 : j = j₁
      · subst hj1
        rw [Equiv.swap_apply_right]
        have h1 : ¬ (m + 1 < m) := by omega
        have h2 : m + 1 ≠ m := by omega
        simp only [j₀, j₁, lt_irrefl, h1, h2, ↓reduceDIte, ↓reduceIte]
      · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
        have hlt : j.val < m := by
          have := j.isLt
          have hne0 : j.val ≠ m := fun h => hj0 (Fin.ext h)
          have hne1 : j.val ≠ m + 1 := fun h => hj1 (Fin.ext h)
          omega
        simp only [hlt, ↓reduceDIte]
  rw [hcomp, mixedDiscriminant_perm]

private theorem mixedDiscriminant_appendPair_add_smul_left {m : ℕ}
    (Q : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (X Y B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (t : ℝ) :
    mixedDiscriminant (appendPair Q (X + t • Y) B) =
      mixedDiscriminant (appendPair Q X B) + t * mixedDiscriminant (appendPair Q Y B) := by
  have h := mixedDiscriminant_update_add_smul (appendPair Q X B) ⟨m, by omega⟩ X Y t
  rwa [appendPair_update_left, appendPair_update_left, appendPair_update_left] at h

private theorem mixedDiscriminant_appendPair_add_smul_both {m : ℕ}
    (Q : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (X Y : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (t : ℝ) :
    mixedDiscriminant (appendPair Q (X + t • Y) (X + t • Y)) =
      mixedDiscriminant (appendPair Q X X) +
        2 * t * mixedDiscriminant (appendPair Q X Y) +
        t ^ 2 * mixedDiscriminant (appendPair Q Y Y) := by
  rw [mixedDiscriminant_appendPair_add_smul_left,
    mixedDiscriminant_appendPair_comm Q (X + t • Y) X,
    mixedDiscriminant_appendPair_comm Q (X + t • Y) Y,
    mixedDiscriminant_appendPair_add_smul_left,
    mixedDiscriminant_appendPair_add_smul_left,
    mixedDiscriminant_appendPair_comm Q Y X]
  ring

private theorem mixedDiscriminant_pos_of_posDef {n : ℕ}
    {T : Fin n → Matrix (Fin n) (Fin n) ℝ} (hT : ∀ j, (T j).PosDef) :
    0 < mixedDiscriminant T := by
  rw [mixedDiscriminant_pos_iff_exists_linearIndependent (fun j => (hT j).posSemidef)]
  refine ⟨fun j => Pi.single j 1, fun j => ?_, Pi.linearIndependent_single_one (Fin n) ℝ⟩
  obtain ⟨U, hU⟩ := (hT j).isUnit
  refine ⟨(↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single j 1, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hU, Units.mul_inv, Matrix.one_mulVec]

/-- Inverse of `i.succAbove` on `x ≠ i`. -/
private def predOfNe {n : ℕ} (i x : Fin (n + 1)) (h : x ≠ i) : Fin n :=
  if _ : x.val < i.val then ⟨x.val, by have := i.isLt; omega⟩
  else ⟨x.val - 1, by have := x.isLt; have hne : x.val ≠ i.val := fun e => h (Fin.ext e); omega⟩

private theorem succAbove_predOfNe {n : ℕ} (i x : Fin (n + 1)) (h : x ≠ i) :
    i.succAbove (predOfNe i x h) = x := by
  ext
  unfold predOfNe Fin.succAbove
  split_ifs with h1 h2 <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;>
    have hne : x.val ≠ i.val := fun e => h (Fin.ext e) <;> omega

private theorem predOfNe_succAbove {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    predOfNe i (i.succAbove k) (i.succAbove_ne k) = k :=
  i.succAbove_right_injective (succAbove_predOfNe i (i.succAbove k) (i.succAbove_ne k))

/-- Bijection between `{σ : Perm (Fin (n + 1)) | σ i = j}` and `Perm (Fin n)` via `succAbove`. -/
private noncomputable def permFixEquiv {n : ℕ} (i j : Fin (n + 1)) :
    {σ : Equiv.Perm (Fin (n + 1)) // σ i = j} ≃ Equiv.Perm (Fin n) where
  toFun σ :=
    { toFun := fun k => predOfNe j (σ.val (i.succAbove k)) fun h =>
        i.succAbove_ne k (σ.val.injective (h.trans σ.property.symm))
      invFun := fun k => predOfNe i (σ.val.symm (j.succAbove k)) fun h =>
        j.succAbove_ne k (by
          have h1 := congrArg σ.val h; rwa [Equiv.apply_symm_apply, σ.property] at h1)
      left_inv := fun k => by
        apply i.succAbove_right_injective
        dsimp only
        rw [succAbove_predOfNe, succAbove_predOfNe, Equiv.symm_apply_apply]
      right_inv := fun k => by
        apply j.succAbove_right_injective
        dsimp only
        rw [succAbove_predOfNe, succAbove_predOfNe, Equiv.apply_symm_apply] }
  invFun τ :=
    ⟨{ toFun := fun x => if hx : x = i then j else j.succAbove (τ (predOfNe i x hx))
       invFun := fun y => if hy : y = j then i else i.succAbove (τ.symm (predOfNe j y hy))
       left_inv := fun x => by
         by_cases hx : x = i
         · subst hx; simp only [↓reduceDIte]
         · simp only [hx, j.succAbove_ne, ↓reduceDIte, predOfNe_succAbove, Equiv.symm_apply_apply]
           exact succAbove_predOfNe i x hx
       right_inv := fun y => by
         by_cases hy : y = j
         · subst hy; simp only [↓reduceDIte]
         · simp only [hy, i.succAbove_ne, ↓reduceDIte, predOfNe_succAbove, Equiv.apply_symm_apply]
           exact succAbove_predOfNe j y hy },
      by simp only [Equiv.coe_fn_mk, ↓reduceDIte]⟩
  left_inv := fun ⟨σ, hσ⟩ => by
    apply Subtype.ext
    ext x
    by_cases hx : x = i
    · subst hx; simp only [Equiv.coe_fn_mk, ↓reduceDIte, hσ]
    · simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte, succAbove_predOfNe]
  right_inv := fun τ => by
    apply Equiv.ext
    intro k
    apply j.succAbove_right_injective
    simp only [Equiv.coe_fn_mk, i.succAbove_ne, ↓reduceDIte, predOfNe_succAbove]

/-- Principal-minor expansion of `mixedDiscriminant` when the last matrix is the rank-1 matrix
`Matrix.single i i 1`. -/
private theorem mixedDiscriminant_snoc_single {R : Type*} [CommRing R] {n : ℕ}
    (T : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (n + 1)) :
    mixedDiscriminant (Fin.snoc (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) R)
        T (Matrix.single i i (1 : R))) =
      mixedDiscriminant (fun r => (T r).submatrix i.succAbove i.succAbove) := by
  let snocT : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Fin.snoc (α := fun _ => Matrix (Fin (n + 1)) (Fin (n + 1)) R) T (Matrix.single i i (1 : R))
  change mixedDiscriminant snocT = _
  rw [mixedDiscriminant_eq_sum_perm, mixedDiscriminant_eq_sum_perm]
  set S : Finset (Equiv.Perm (Fin (n + 1))) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => σ i = Fin.last n
  have hzero : ∀ σ ∈ Finset.univ, σ ∉ S →
      (Matrix.of fun r k : Fin (n + 1) => snocT (σ k) r k).det = 0 := by
    intro σ _ hσ
    have hne : σ i ≠ Fin.last n := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hσ
    set k₀ : Fin (n + 1) := σ.symm (Fin.last n)
    have hk₀_ne : k₀ ≠ i := fun h => hne (by rw [← h, Equiv.apply_symm_apply])
    refine Matrix.det_eq_zero_of_column_eq_zero k₀ fun r => ?_
    simp only [Matrix.of_apply, snocT, k₀, Equiv.apply_symm_apply, Fin.snoc_last,
      Matrix.single_apply, hk₀_ne.symm, and_false, ↓reduceIte]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
  refine Finset.sum_bij (fun σ hσ => permFixEquiv i (Fin.last n) ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun σ₁ h₁ σ₂ h₂ heq => by
      have := (permFixEquiv i (Fin.last n)).injective heq
      exact congrArg Subtype.val this)
    (fun τ _ => ⟨((permFixEquiv i (Fin.last n)).symm τ).val,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((permFixEquiv i (Fin.last n)).symm τ).property⟩,
      by simp only [Subtype.coe_eta, Equiv.apply_symm_apply]⟩) ?_
  intro σ hσ
  have hσi : σ i = Fin.last n := (Finset.mem_filter.mp hσ).2
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun r k => snocT (σ k) r k
  rw [Matrix.det_succ_column M i]
  rw [Finset.sum_eq_single i]
  · have hMii : M i i = 1 := by
      simp only [M, snocT, Matrix.of_apply, hσi, Fin.snoc_last, Matrix.single_apply, and_self,
        ↓reduceIte]
    have hsign : (-1 : R) ^ (i.val + i.val) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hMii, mul_one, hsign, one_mul]
    congr 1
    ext a b
    simp only [M, Matrix.submatrix_apply, Matrix.of_apply]
    have hσb : σ (i.succAbove b) =
        (Fin.last n).succAbove (permFixEquiv i (Fin.last n) ⟨σ, hσi⟩ b) := by
      simp only [permFixEquiv, Equiv.coe_fn_mk, succAbove_predOfNe]
    rw [hσb, Fin.succAbove_last]
    dsimp only [snocT]
    rw [Fin.snoc_castSucc]
  · intro r _ hri
    have hMri : M r i = 0 := by
      simp only [M, snocT, Matrix.of_apply, hσi, Fin.snoc_last, Matrix.single_apply, hri.symm,
        false_and, ↓reduceIte]
    rw [hMri, mul_zero, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Spectral congruence reducing a positive-definite real matrix `M` to the identity:
`Pᵀ * M * P = 1` with `IsUnit P`. -/
private theorem exists_congruence_one_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ Pᵀ * M * P = 1 := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let ev : Fin n → ℝ := hM.isHermitian.eigenvalues
  let d : Fin n → ℝ := fun i => (Real.sqrt (ev i))⁻¹
  let P : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal d
  have hev_pos : ∀ i, 0 < ev i := hM.eigenvalues_pos
  have hU_mem := hM.isHermitian.eigenvectorUnitary.property
  have hUtU : Uᵀ * U = 1 := by
    have h := hU_mem.1
    simpa only [U, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : M = U * Matrix.diagonal ev * Uᵀ := by
    have h := hM.isHermitian.spectral_theorem
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hP_unit : IsUnit P := by
    have hU_unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr <| by
      have hdet : Uᵀ.det * U.det = 1 := by rw [← Matrix.det_mul, hUtU, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet)
    have hD_unit : IsUnit (Matrix.diagonal d) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
      refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
      exact inv_ne_zero (Real.sqrt_pos.mpr (hev_pos i)).ne'
    exact hU_unit.mul hD_unit
  refine ⟨P, hP_unit, ?_⟩
  have hPt : Pᵀ = Matrix.diagonal d * Uᵀ := by
    simp only [P, Matrix.transpose_mul, Matrix.diagonal_transpose]
  rw [hPt, hspec]
  calc Matrix.diagonal d * Uᵀ * (U * Matrix.diagonal ev * Uᵀ) * (U * Matrix.diagonal d)
      = Matrix.diagonal d * ((Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U)) * Matrix.diagonal d := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal d * Matrix.diagonal ev * Matrix.diagonal d := by
        rw [hUtU, Matrix.one_mul, Matrix.mul_one]
    _ = Matrix.diagonal (fun i => d i * ev i * d i) := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    _ = 1 := by
        rw [← Matrix.diagonal_one]
        congr 1
        funext i
        have hsq : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i := Real.mul_self_sqrt (hev_pos i).le
        have hne : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr (hev_pos i)).ne'
        dsimp only [d]
        calc (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹
            = (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i) * Real.sqrt (ev i)) *
                (Real.sqrt (ev i))⁻¹ := by rw [hsq]
          _ = ((Real.sqrt (ev i))⁻¹ * Real.sqrt (ev i)) *
                (Real.sqrt (ev i) * (Real.sqrt (ev i))⁻¹) := by ring
          _ = 1 * 1 := by rw [inv_mul_cancel₀ hne, mul_inv_cancel₀ hne]
          _ = 1 := one_mul 1

/-- Linear-vs-quadratic vanishing: if `c₁ * s ≤ c₂ * s ^ 2` for all `s : ℝ`, then `c₁ = 0`. -/
private theorem eq_zero_of_mul_le_mul_sq {c₁ c₂ : ℝ} (h : ∀ s : ℝ, c₁ * s ≤ c₂ * s ^ 2) :
    c₁ = 0 := by
  by_contra hc₁
  have hpos : 0 < |c₂| + 1 := by positivity
  set s : ℝ := c₁ / (2 * (|c₂| + 1))
  have hs := h s
  have hc2_le : c₂ ≤ |c₂| := le_abs_self c₂
  have hsq : c₂ * s ^ 2 ≤ (|c₂| + 1) * s ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
  have hcalc : c₁ * s - (|c₂| + 1) * s ^ 2 = c₁ ^ 2 / (4 * (|c₂| + 1)) := by
    dsimp only [s]
    field_simp
    ring
  have hgt : 0 < c₁ ^ 2 / (4 * (|c₂| + 1)) := div_pos (sq_pos_of_ne_zero hc₁) (by positivity)
  linarith

/-- First-variation polarization: if `D(Q, X, B) = 0` and `D(Q, X, X) = 0` with `Q, B` positive
definite and `X` symmetric, then `D(Q, X, Y) = 0` for every symmetric matrix `Y`. -/
private theorem mixedDiscriminant_appendPair_eq_zero_forall_symm {m : ℕ}
    {Q : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hQ : ∀ r, (Q r).PosDef)
    {X B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hX : X.IsSymm) (hB : B.PosDef)
    (hXB : mixedDiscriminant (appendPair Q X B) = 0)
    (hXX : mixedDiscriminant (appendPair Q X X) = 0) :
    ∀ Y : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ, Y.IsSymm →
      mixedDiscriminant (appendPair Q X Y) = 0 := by
  have hBB_pos : 0 < mixedDiscriminant (appendPair Q B B) := by
    refine mixedDiscriminant_pos_of_posDef fun j => ?_
    simp only [appendPair]
    split_ifs with h1 h2
    · exact hQ ⟨j.val, h1⟩
    · exact hB
    · exact hB
  intro Y hY
  have hquad : ∀ s : ℝ,
      2 * mixedDiscriminant (appendPair Q X Y) * mixedDiscriminant (appendPair Q B B) * s ≤
        ((mixedDiscriminant (appendPair Q Y B)) ^ 2 -
          mixedDiscriminant (appendPair Q Y Y) * mixedDiscriminant (appendPair Q B B)) * s ^ 2 := by
    intro s
    have haf := mixedDiscriminant_alexandrov_fenchel Q (fun r => (hQ r).posSemidef)
      (hX.add (hY.smul s)) hB.posSemidef
    simp only [← appendPair_eq_snoc] at haf
    rw [mixedDiscriminant_appendPair_add_smul_both, mixedDiscriminant_appendPair_add_smul_left,
      hXX, hXB, zero_add, zero_add] at haf
    nlinarith
  have hprod0 := eq_zero_of_mul_le_mul_sq hquad
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hBB_pos.ne')).resolve_left h2ne

/-- Base case (`2 × 2`) of Alexandrov nondegeneracy. -/
private theorem eq_zero_of_mixedDiscriminant_forall_symm_two
    (Q : Fin 0 → Matrix (Fin 2) (Fin 2) ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X.IsSymm)
    (hall : ∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Y.IsSymm →
      mixedDiscriminant (appendPair Q X Y) = 0) : X = 0 := by
  have h2 : ∀ Y : Matrix (Fin 2) (Fin 2) ℝ,
      mixedDiscriminant (appendPair Q X Y) =
        X 0 0 * Y 1 1 - X 1 0 * Y 0 1 + (Y 0 0 * X 1 1 - Y 1 0 * X 0 1) := by
    intro Y
    rw [mixedDiscriminant_eq_sum_perm]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    have hap0 : appendPair Q X Y 0 = X := by
      simp only [appendPair, Fin.val_zero, lt_irrefl, ↓reduceDIte, ↓reduceIte]
    have hap1 : appendPair Q X Y 1 = Y := by
      simp only [appendPair, Fin.val_one, Nat.not_lt_zero, ↓reduceDIte, one_ne_zero, ↓reduceIte]
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Equiv.Perm.one_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hap0, hap1]
    ring
  have hE00 : (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ)).IsSymm := by
    ext a b; simp only [Matrix.transpose_apply, Matrix.single_apply, and_comm]
  have hE11 : (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℝ)).IsSymm := by
    ext a b; simp only [Matrix.transpose_apply, Matrix.single_apply, and_comm]
  have hE01 : (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ) +
      Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℝ)).IsSymm := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply] <;> norm_num
  have h0 := hall _ hE00
  have h1 := hall _ hE11
  have h01 := hall _ hE01
  rw [h2] at h0 h1 h01
  simp only [Matrix.single_apply, Matrix.add_apply] at h0 h1 h01
  have hsym : X 1 0 = X 0 1 := hX.apply 0 1
  have hx00 : X 0 0 = 0 := by norm_num at h1; linarith
  have hx11 : X 1 1 = 0 := by norm_num at h0; linarith
  have hx01 : X 0 1 = 0 := by norm_num at h01; linarith
  ext a b
  fin_cases a <;> fin_cases b <;> simp only [Matrix.zero_apply]
  · exact hx00
  · exact hx01
  · change X 1 0 = 0; rw [hsym]; exact hx01
  · exact hx11

/-- Congruence invariance of the Alexandrov vanishing hypothesis
`∀ Y, Y.IsSymm → D(Q, X, Y) = 0`. -/
private theorem mixedDiscriminant_appendPair_congr_eq_zero {m : ℕ}
    {Q : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    {X P : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hP_unit : IsUnit P)
    (hall : ∀ Y : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ, Y.IsSymm →
      mixedDiscriminant (appendPair Q X Y) = 0)
    (Y : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (hY : Y.IsSymm) :
    mixedDiscriminant (appendPair (fun r => Pᵀ * Q r * P) (Pᵀ * X * P) Y) = 0 := by
  obtain ⟨U, hU⟩ := hP_unit
  set Pinv : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := (U⁻¹ : (Matrix _ _ _)ˣ).val
  have hPinvP : Pinv * P = 1 := by rw [← hU]; exact Units.inv_mul U
  set Y₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Pinvᵀ * Y * Pinv
  have hY₀_sym : Y₀.IsSymm := by
    dsimp only [Y₀, Matrix.IsSymm]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hY.eq,
      Matrix.mul_assoc]
  have hPY₀P : Pᵀ * Y₀ * P = Y := by
    calc Pᵀ * (Pinvᵀ * Y * Pinv) * P
        = (Pinv * P)ᵀ * Y * (Pinv * P) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Y := by rw [hPinvP, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have htuple : appendPair (fun r => Pᵀ * Q r * P) (Pᵀ * X * P) Y =
      fun j => Pᵀ * appendPair Q X Y₀ j * P := by
    ext j a b
    simp only [appendPair]
    split_ifs
    · rfl
    · rfl
    · rw [hPY₀P]
  rw [htuple, mixedDiscriminant_transpose_mul_mul, hall Y₀ hY₀_sym, mul_zero]

/-- Reorder `appendPair Q' M₁ M₂` by moving `Q' (Fin.last k)` to the final `Fin.snoc` slot. -/
private theorem mixedDiscriminant_appendPair_snoc_last {k : ℕ}
    (Q' : Fin (k + 1) → Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ)
    (M₁ M₂ : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) :
    mixedDiscriminant (appendPair Q' M₁ M₂) =
      mixedDiscriminant
        (Fin.snoc (α := fun _ => Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ)
          (appendPair (fun r : Fin k => Q' r.castSucc) M₁ M₂) (Q' (Fin.last k))) := by
  set τ : Equiv.Perm (Fin (k + 3)) :=
    Equiv.swap ⟨k, by omega⟩ ⟨k + 2, by omega⟩ * Equiv.swap ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
  have hcomp : appendPair Q' M₁ M₂ =
      Fin.snoc (α := fun _ => Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ)
        (appendPair (fun r : Fin k => Q' r.castSucc) M₁ M₂) (Q' (Fin.last k)) ∘ τ := by
    funext j
    simp only [Function.comp_apply, τ, Equiv.Perm.mul_apply]
    by_cases hj : j.val < k
    · have hne0 : j ≠ ⟨k, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hne1 : j ≠ ⟨k + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hne2 : j ≠ ⟨k + 2, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne0 hne2]
      have hcast : j = Fin.castSucc ⟨j.val, by omega⟩ := Fin.ext rfl
      conv_rhs => rw [hcast]
      rw [Fin.snoc_castSucc]
      simp only [appendPair, show j.val < k + 1 by omega, hj, ↓reduceDIte]
      rfl
    · by_cases hjk : j.val = k
      · rw [show j = ⟨k, by omega⟩ from Fin.ext hjk]
        have hne1 : (⟨k, by omega⟩ : Fin (k + 3)) ≠ ⟨k + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hne2 : (⟨k, by omega⟩ : Fin (k + 3)) ≠ ⟨k + 2, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_left,
          show (⟨k + 2, by omega⟩ : Fin (k + 3)) = Fin.last (k + 2) from Fin.ext rfl, Fin.snoc_last]
        simp only [appendPair, show k < k + 1 by omega, ↓reduceDIte]
        rfl
      · by_cases hjk1 : j.val = k + 1
        · rw [show j = ⟨k + 1, by omega⟩ from Fin.ext hjk1,
            Equiv.swap_apply_left, Equiv.swap_apply_right,
            show (⟨k, by omega⟩ : Fin (k + 3)) = Fin.castSucc ⟨k, by omega⟩ from Fin.ext rfl,
            Fin.snoc_castSucc]
          simp only [appendPair, lt_irrefl, ↓reduceDIte, ↓reduceIte]
        · have hjk2 : j.val = k + 2 := by have := j.isLt; omega
          rw [show j = ⟨k + 2, by omega⟩ from Fin.ext hjk2, Equiv.swap_apply_right]
          have hne0 : (⟨k + 1, by omega⟩ : Fin (k + 3)) ≠ ⟨k, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hne2 : (⟨k + 1, by omega⟩ : Fin (k + 3)) ≠ ⟨k + 2, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne2,
            show (⟨k + 1, by omega⟩ : Fin (k + 3)) =
              Fin.castSucc ⟨k + 1, by omega⟩ from Fin.ext rfl,
            Fin.snoc_castSucc]
          dsimp only [appendPair]
          split_ifs <;> first | rfl | omega
  rw [hcomp, mixedDiscriminant_perm]

private abbrev snocMat {k : ℕ} (T : Fin (k + 2) → Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ)
    (Z : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) :
    Fin (k + 3) → Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ :=
  Fin.snoc (α := fun _ => Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) T Z

/-- Testing `D(Q', X', E_{ii}) = 0` with `Q' (Fin.last k) = 1` forces each principal minor
`D(Q₀^{(i)}, X'^{(i)}, 1) = 0`. -/
private theorem mixedDiscriminant_submatrix_one_eq_zero {k : ℕ}
    (Q' : Fin (k + 1) → Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) (hQ'_last : Q' (Fin.last k) = 1)
    (X' : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ)
    (hall' : ∀ Y : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ, Y.IsSymm →
      mixedDiscriminant (appendPair Q' X' Y) = 0) (i : Fin (k + 3)) :
    mixedDiscriminant
      (appendPair (fun r : Fin k => (Q' r.castSucc).submatrix i.succAbove i.succAbove)
        (X'.submatrix i.succAbove i.succAbove) 1) = 0 := by
  set Q₀ : Fin k → Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ := fun r => Q' r.castSucc
  have hEi_sym : (Matrix.single i i (1 : ℝ)).IsSymm := by
    ext a b; simp only [Matrix.transpose_apply, Matrix.single_apply, and_comm]
  have h0 := hall' (Matrix.single i i 1) hEi_sym
  rw [mixedDiscriminant_appendPair_snoc_last Q' X' (Matrix.single i i 1)] at h0
  have hswap : snocMat (appendPair Q₀ X' (Matrix.single i i 1)) (Q' (Fin.last k)) =
      snocMat (appendPair Q₀ X' (Q' (Fin.last k))) (Matrix.single i i 1) ∘
        Equiv.swap ⟨k + 1, by omega⟩ (Fin.last (k + 2)) := by
    have hmid : ∀ M₁ M₂ M₃ : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ,
        snocMat (appendPair Q₀ M₁ M₂) M₃ ⟨k + 1, by omega⟩ = M₂ := fun M₁ M₂ M₃ => by
      rw [show (⟨k + 1, by omega⟩ : Fin (k + 3)) = Fin.castSucc ⟨k + 1, by omega⟩ from Fin.ext rfl]
      dsimp only [snocMat]; rw [Fin.snoc_castSucc]
      simp only [appendPair, show ¬(k + 1 < k) by omega, show k + 1 ≠ k by omega, ↓reduceDIte,
        ↓reduceIte]
    funext j
    simp only [Function.comp_apply]
    by_cases hj1 : j = ⟨k + 1, by omega⟩
    · subst hj1; rw [Equiv.swap_apply_left, hmid]; dsimp only [snocMat]; rw [Fin.snoc_last]
    · by_cases hj2 : j = Fin.last (k + 2)
      · subst hj2; rw [Equiv.swap_apply_right, hmid]; dsimp only [snocMat]; rw [Fin.snoc_last]
      · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
        have hlt : j.val < k + 2 := by
          have := j.isLt; have : j.val ≠ k + 2 := fun h => hj2 (Fin.ext h); omega
        have hcast : j = Fin.castSucc ⟨j.val, hlt⟩ := Fin.ext rfl
        dsimp only [snocMat]
        rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
        have : j.val ≠ k + 1 := fun h => hj1 (Fin.ext h)
        simp only [appendPair]; split_ifs <;> first | rfl | omega
  change mixedDiscriminant (snocMat (appendPair Q₀ X' (Matrix.single i i 1)) (Q' (Fin.last k))) = 0
    at h0
  rw [hswap, mixedDiscriminant_perm, hQ'_last] at h0
  dsimp only [snocMat] at h0
  rw [mixedDiscriminant_snoc_single] at h0
  have hsub_eq : (fun r : Fin (k + 2) =>
        (appendPair Q₀ X' 1 r).submatrix i.succAbove i.succAbove) =
      appendPair (fun r : Fin k => (Q₀ r).submatrix i.succAbove i.succAbove)
        (X'.submatrix i.succAbove i.succAbove) 1 := by
    ext r a b
    simp only [appendPair, Matrix.submatrix_apply]
    split_ifs
    · rfl
    · rfl
    · simp only [Matrix.one_apply, (i.succAbove_right_injective).eq_iff]
  rwa [hsub_eq] at h0

/-- Expanding `Q' (Fin.last k) = 1 = ∑ i, E_{ii}` inside `D(Q', X', X') = 0` shows that the sum of
principal minor discriminants `D(Q₀^{(i)}, X'^{(i)}, X'^{(i)})` vanishes. -/
private theorem sum_mixedDiscriminant_submatrix_self_eq_zero {k : ℕ}
    (Q' : Fin (k + 1) → Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) (hQ'_last : Q' (Fin.last k) = 1)
    (X' : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) (hX'_sym : X'.IsSymm)
    (hall' : ∀ Y : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ, Y.IsSymm →
      mixedDiscriminant (appendPair Q' X' Y) = 0) :
    ∑ i : Fin (k + 3),
      mixedDiscriminant
        (appendPair (fun r : Fin k => (Q' r.castSucc).submatrix i.succAbove i.succAbove)
          (X'.submatrix i.succAbove i.succAbove) (X'.submatrix i.succAbove i.succAbove)) = 0 := by
  set Q₀ : Fin k → Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ := fun r => Q' r.castSucc
  have hXX0 := hall' X' hX'_sym
  rw [mixedDiscriminant_appendPair_snoc_last Q' X' X', hQ'_last] at hXX0
  have hone_sum : (1 : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) =
      ∑ i : Fin (k + 3), Matrix.single i i (1 : ℝ) := by
    ext a b
    simp only [Matrix.one_apply, Matrix.sum_apply, Matrix.single_apply]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, Finset.sum_eq_single a]
      · simp only [and_self, ↓reduceIte]
      · intro c _ hca; simp only [hca, and_false, ↓reduceIte]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · rw [ite_eq_right hab]; symm
      refine Finset.sum_eq_zero fun c _ => ?_
      have : ¬(c = a ∧ c = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
      simp only [this, ↓reduceIte]
  have hupd : ∀ (Z₀ Z : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ),
      Function.update (snocMat (appendPair Q₀ X' X') Z₀) (Fin.last (k + 2)) Z =
        snocMat (appendPair Q₀ X' X') Z := fun Z₀ Z => by
    funext j
    by_cases hj : j = Fin.last (k + 2)
    · subst hj; simp only [Function.update_self, snocMat, Fin.snoc_last]
    · rw [Function.update_of_ne hj]
      have hlt : j.val < k + 2 := by
        have := j.isLt; have : j.val ≠ k + 2 := fun h => hj (Fin.ext h); omega
      rw [show j = Fin.castSucc ⟨j.val, hlt⟩ from Fin.ext rfl]
      simp only [snocMat, Fin.snoc_castSucc]
  change mixedDiscriminant (snocMat (appendPair Q₀ X' X') 1) = 0 at hXX0
  rw [← hupd 1 1, hone_sum, mixedDiscriminant_update_sum] at hXX0
  rw [← hXX0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hupd]; dsimp only [snocMat]; rw [mixedDiscriminant_snoc_single]
  congr 1; funext r; simp only [appendPair]; split_ifs <;> rfl

/-- A `(k + 3) × (k + 3)` matrix whose every `(k + 2) × (k + 2)` principal submatrix vanishes
is `0`. -/
private theorem eq_zero_of_submatrix_succAbove_eq_zero {k : ℕ}
    {X' : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ}
    (h : ∀ i : Fin (k + 3), X'.submatrix i.succAbove i.succAbove = 0) : X' = 0 := by
  ext a b
  have hcard : 0 < (Finset.univ \ ({a, b} : Finset (Fin (k + 3)))).card := by
    have h1 : ({a, b} : Finset (Fin (k + 3))).card ≤ 2 := Finset.card_le_two
    have h2 : (Finset.univ \ ({a, b} : Finset (Fin (k + 3)))).card ≥
        (Finset.univ : Finset (Fin (k + 3))).card - ({a, b} : Finset (Fin (k + 3))).card :=
      Finset.le_card_sdiff _ _
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
  have hia : a ≠ i := fun h' => (Finset.mem_sdiff.mp hi).2 (by simp only [h', Finset.mem_insert,
    true_or])
  have hib : b ≠ i := fun h' => (Finset.mem_sdiff.mp hi).2 (by simp only [h', Finset.mem_insert,
    Finset.mem_singleton, or_true])
  have hsub := congrArg (fun M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ =>
    M (predOfNe i a hia) (predOfNe i b hib)) (h i)
  simp only [Matrix.submatrix_apply, Matrix.zero_apply,
    succAbove_predOfNe i a hia, succAbove_predOfNe i b hib] at hsub
  exact hsub

/-- Core Alexandrov nondegeneracy by induction on `m`: if `D(Q, X, Y) = 0` for every symmetric
matrix `Y`, with `Q` positive definite and `X` symmetric, then `X = 0`. -/
private theorem eq_zero_of_mixedDiscriminant_forall_symm : ∀ (m : ℕ)
    (Q : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (_ : ∀ r, (Q r).PosDef)
    (X : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (_ : X.IsSymm)
    (_ : ∀ Y : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ, Y.IsSymm →
      mixedDiscriminant (appendPair Q X Y) = 0), X = 0
  | 0, Q, _, X, hX, hall => eq_zero_of_mixedDiscriminant_forall_symm_two Q X hX hall
  | k + 1, Q, hQ, X, hX, hall => by
    obtain ⟨P, hP_unit, hP_last⟩ := exists_congruence_one_of_posDef (hQ (Fin.last k))
    set Q' : Fin (k + 1) → Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ := fun r => Pᵀ * Q r * P
    set X' : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ := Pᵀ * X * P
    have hQ'_pd : ∀ r, (Q' r).PosDef := fun r => by
      have hconj := (Matrix.IsUnit.posDef_star_left_conjugate_iff hP_unit (x := Q r)).mpr (hQ r)
      simpa only [Q', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hconj
    have hX'_sym : X'.IsSymm := by
      dsimp only [X', Matrix.IsSymm]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX.eq,
        Matrix.mul_assoc]
    have hall' := mixedDiscriminant_appendPair_congr_eq_zero hP_unit hall
    have hminor_one := mixedDiscriminant_submatrix_one_eq_zero Q' hP_last X' hall'
    have hsum_zero := sum_mixedDiscriminant_submatrix_self_eq_zero Q' hP_last X' hX'_sym hall'
    have hQ₀i_all : ∀ (i : Fin (k + 3)) (r : Fin k),
        ((Q' r.castSucc).submatrix i.succAbove i.succAbove).PosDef := fun i r =>
      (hQ'_pd r.castSucc).submatrix i.succAbove_right_injective
    have hX'i_sym_all : ∀ i : Fin (k + 3), (X'.submatrix i.succAbove i.succAbove).IsSymm :=
      fun i => by ext a b; exact hX'_sym.apply (i.succAbove a) (i.succAbove b)
    have hnonpos : ∀ i : Fin (k + 3),
        mixedDiscriminant
          (appendPair (fun r : Fin k => (Q' r.castSucc).submatrix i.succAbove i.succAbove)
            (X'.submatrix i.succAbove i.succAbove) (X'.submatrix i.succAbove i.succAbove)) ≤ 0 := by
      intro i
      have haf := mixedDiscriminant_alexandrov_fenchel
        (fun r : Fin k => (Q' r.castSucc).submatrix i.succAbove i.succAbove)
        (fun r => (hQ₀i_all i r).posSemidef) (hX'i_sym_all i) Matrix.PosDef.one.posSemidef
      simp only [← appendPair_eq_snoc] at haf
      rw [hminor_one i, zero_pow (by decide)] at haf
      have h11_pos : 0 < mixedDiscriminant
          (appendPair (fun r : Fin k => (Q' r.castSucc).submatrix i.succAbove i.succAbove)
            1 1) := by
        refine mixedDiscriminant_pos_of_posDef fun j => ?_
        simp only [appendPair]
        split_ifs with h1 _
        · exact hQ₀i_all i ⟨j.val, h1⟩
        · exact Matrix.PosDef.one
        · exact Matrix.PosDef.one
      exact nonpos_of_mul_nonpos_left haf h11_pos
    have heach_zero : ∀ i : Fin (k + 3),
        mixedDiscriminant
          (appendPair (fun r : Fin k => (Q' r.castSucc).submatrix i.succAbove i.succAbove)
            (X'.submatrix i.succAbove i.succAbove) (X'.submatrix i.succAbove i.succAbove)) = 0 := by
      have hneg_sum : ∑ i : Fin (k + 3),
          -mixedDiscriminant
            (appendPair (fun r : Fin k => (Q' r.castSucc).submatrix i.succAbove i.succAbove)
              (X'.submatrix i.succAbove i.succAbove)
              (X'.submatrix i.succAbove i.succAbove)) = 0 := by
        rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        neg_nonneg.mpr (hnonpos i)).mp hneg_sum
      intro i
      exact neg_eq_zero.mp (hall0 i (Finset.mem_univ i))
    have hX'_zero : X' = 0 := eq_zero_of_submatrix_succAbove_eq_zero fun i =>
      eq_zero_of_mixedDiscriminant_forall_symm k _ (hQ₀i_all i) _ (hX'i_sym_all i)
        (mixedDiscriminant_appendPair_eq_zero_forall_symm (hQ₀i_all i) (hX'i_sym_all i)
          Matrix.PosDef.one (hminor_one i) (heach_zero i))
    obtain ⟨U, hU⟩ := hP_unit
    set Pinv : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ := (U⁻¹ : (Matrix _ _ _)ˣ).val
    have hPPinv : P * Pinv = 1 := by rw [← hU]; exact Units.mul_inv U
    calc X = (P * Pinv)ᵀ * X * (P * Pinv) := by
          rw [hPPinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = Pinvᵀ * X' * Pinv := by
          rw [Matrix.transpose_mul]; simp only [X', Matrix.mul_assoc]
      _ = 0 := by rw [hX'_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- **Alexandrov's (1938) positive-definite mixed-discriminant equality theorem**:
for positive-definite `Q₀, …, Q_{m-1}, B` and symmetric `A`,
`D(Q, A, A) * D(Q, B, B) = D(Q, A, B) ^ 2` holds if and only if `A = t • B` for some `t : ℝ`. -/
theorem mixedDiscriminant_alexandrov_fenchel_eq_iff {m : ℕ}
    {Q : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hQ : ∀ r, (Q r).PosDef)
    {A B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    Matrix.mixedDiscriminant (Matrix.appendPair Q A A) *
        Matrix.mixedDiscriminant (Matrix.appendPair Q B B) =
      (Matrix.mixedDiscriminant (Matrix.appendPair Q A B)) ^ 2 ↔
      ∃ t : ℝ, A = t • B := by
  constructor
  · intro heq
    have hBB_pos : 0 < mixedDiscriminant (appendPair Q B B) := by
      refine mixedDiscriminant_pos_of_posDef fun j => ?_
      simp only [appendPair]
      split_ifs with h1 h2
      · exact hQ ⟨j.val, h1⟩
      · exact hB
      · exact hB
    set t : ℝ := mixedDiscriminant (appendPair Q A B) / mixedDiscriminant (appendPair Q B B)
    set X : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := A + (-t) • B
    have hX_sym : X.IsSymm := hA.add ((Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).smul (-t))
    have hXB : mixedDiscriminant (appendPair Q X B) = 0 := by
      rw [mixedDiscriminant_appendPair_add_smul_left]
      dsimp only [t]
      have hne : mixedDiscriminant (appendPair Q B B) ≠ 0 := hBB_pos.ne'
      field_simp
      ring
    have hXX : mixedDiscriminant (appendPair Q X X) = 0 := by
      rw [mixedDiscriminant_appendPair_add_smul_both]
      dsimp only [t]
      have hne : mixedDiscriminant (appendPair Q B B) ≠ 0 := hBB_pos.ne'
      field_simp
      linarith
    have hall := mixedDiscriminant_appendPair_eq_zero_forall_symm hQ hX_sym hB hXB hXX
    have hX0 := eq_zero_of_mixedDiscriminant_forall_symm m Q hQ X hX_sym hall
    refine ⟨t, ?_⟩
    have hsub : A - t • B = 0 := by simpa only [X, neg_smul, ← sub_eq_add_neg] using hX0
    exact sub_eq_zero.mp hsub
  · rintro ⟨t, rfl⟩
    have h1 : mixedDiscriminant (appendPair Q (t • B) B) =
        t * mixedDiscriminant (appendPair Q B B) := by
      have h := mixedDiscriminant_update_smul (appendPair Q B B) ⟨m, by omega⟩ B t
      rwa [appendPair_update_left, appendPair_update_left] at h
    have h2 : mixedDiscriminant (appendPair Q (t • B) (t • B)) =
        t ^ 2 * mixedDiscriminant (appendPair Q B B) := by
      have ha := mixedDiscriminant_update_smul (appendPair Q B (t • B)) ⟨m, by omega⟩ B t
      rw [appendPair_update_left, appendPair_update_left] at ha
      rw [ha, mixedDiscriminant_appendPair_comm, h1]
      ring
    rw [h1, h2]
    ring

/-! ### Part 2: Egorychev's positive-column permanent equality characterization -/

/-- **Egorychev's positive-column permanent Alexandrov–Fenchel equality characterization**
[Egorychev1981]: for strictly positive columns `c₀, …, c_{m-1}, b` and an arbitrary column `a`,
`perm(c, a, a) * perm(c, b, b) = perm(c, a, b) ^ 2 ↔ ∃ t : ℝ, a = t • b`. -/
theorem permanent_alexandrov_fenchel_eq_iff {m : ℕ}
    {c : Fin m → Fin (m + 2) → ℝ} (hc : ∀ r i, 0 < c r i)
    (a : Fin (m + 2) → ℝ) {b : Fin (m + 2) → ℝ} (hb : ∀ i, 0 < b i) :
    (Matrix.of fun i j => Matrix.appendPair c a a j i).permanent *
        (Matrix.of fun i j => Matrix.appendPair c b b j i).permanent =
      (Matrix.of fun i j => Matrix.appendPair c a b j i).permanent ^ 2 ↔
      ∃ t : ℝ, a = t • b := by
  set Q : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := fun r => Matrix.diagonal (c r)
  have hdiag_eq : ∀ x y : Fin (m + 2) → ℝ,
      appendPair Q (Matrix.diagonal x) (Matrix.diagonal y) =
        fun j => Matrix.diagonal (fun i => Matrix.of (fun r s => appendPair c x y s r) i j) := by
    intro x y
    ext j i k
    simp only [Q, appendPair, Matrix.of_apply]
    split_ifs <;> rfl
  have heq := mixedDiscriminant_alexandrov_fenchel_eq_iff
    (Q := Q) (fun r => Matrix.posDef_diagonal_iff.mpr (hc r))
    (Matrix.isSymm_diagonal a) (Matrix.posDef_diagonal_iff.mpr hb)
  rw [hdiag_eq a a, hdiag_eq b b, hdiag_eq a b, mixedDiscriminant_diagonal,
    mixedDiscriminant_diagonal, mixedDiscriminant_diagonal] at heq
  refine heq.trans ⟨fun ⟨t, ht⟩ => ⟨t, funext fun i => ?_⟩, fun ⟨t, ht⟩ => ⟨t, ?_⟩⟩
  · have := congrArg (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ => M i i) ht
    simpa only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul] using this
  · rw [ht]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rfl
    · rw [mul_zero]

/-! ### Part 3: Permanent Laplace expansion, block decomposition, and London's theorem -/

private theorem sum_filter_perm_eq_sum_permFix {R : Type*} [AddCommMonoid R] {n : ℕ}
    (j i : Fin (n + 1)) (f : Equiv.Perm (Fin (n + 1)) → R) (g : Equiv.Perm (Fin n) → R)
    (h : ∀ (σ : Equiv.Perm (Fin (n + 1))) (hσ : σ j = i), f σ = g (permFixEquiv j i ⟨σ, hσ⟩)) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ j = i), f σ =
      ∑ τ : Equiv.Perm (Fin n), g τ :=
  Finset.sum_bij (fun σ hσ => permFixEquiv j i ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ heq => congrArg Subtype.val ((permFixEquiv j i).injective heq))
    (fun τ _ => ⟨((permFixEquiv j i).symm τ).val,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((permFixEquiv j i).symm τ).property⟩,
      by simp only [Subtype.coe_eta, Equiv.apply_symm_apply]⟩)
    (fun σ hσ => h σ (Finset.mem_filter.mp hσ).2)

/-- Row Laplace expansion of `Matrix.permanent` along row `i`. -/
private theorem permanent_eq_sum_row_submatrix {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (n + 1)) :
    A.permanent = ∑ j : Fin (n + 1), A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  unfold Matrix.permanent
  have hpart : (∑ σ : Equiv.Perm (Fin (n + 1)), ∏ k : Fin (n + 1), A (σ k) k) =
      ∑ j : Fin (n + 1),
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ j = i),
          ∏ k : Fin (n + 1), A (σ k) k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin (n + 1)) => σ.symm i)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => by rw [← h, Equiv.apply_symm_apply],
      fun h => by rw [← h, Equiv.symm_apply_apply]⟩
  rw [hpart]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine sum_filter_perm_eq_sum_permFix j i _ _ fun σ hσj => ?_
  rw [Fin.prod_univ_succAbove _ j]
  conv_lhs => rw [hσj]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Matrix.submatrix_apply]
  have hval : σ (j.succAbove k) = i.succAbove (permFixEquiv j i ⟨σ, hσj⟩ k) := by
    simp only [permFixEquiv, Equiv.coe_fn_mk, succAbove_predOfNe]
  rw [hval]

/-- Column Laplace expansion of `Matrix.permanent` along column `j`. -/
private theorem permanent_eq_sum_col_submatrix {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) :
    A.permanent = ∑ i : Fin (n + 1), A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose, permanent_eq_sum_row_submatrix Aᵀ j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_apply, ← Matrix.permanent_transpose]
  rfl

/-- Exact subset expansion of `∏ (a k + t * h k)` isolating the constant, linear, and `|s| ≥ 2`
remainder terms. -/
private theorem prod_add_smul_split_tail {n : ℕ} (a h : Fin (n + 1) → ℝ) (t : ℝ) :
    (∏ k : Fin (n + 1), (a k + t * h k)) - (∏ k : Fin (n + 1), a k) -
        t * ∑ r : Fin (n + 1), h r * ∏ k : Fin n, a (r.succAbove k) =
      ∑ s ∈ (Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun s => 2 ≤ s.card),
        (∏ k ∈ sᶜ, a k) * ∏ k ∈ s, (t * h k) := by
  have hcomm_prod : ∏ k : Fin (n + 1), (a k + t * h k) =
      ∑ s : Finset (Fin (n + 1)), (∏ k ∈ sᶜ, a k) * ∏ k ∈ s, (t * h k) := by
    rw [show (∏ k : Fin (n + 1), (a k + t * h k)) = ∏ k : Fin (n + 1), (t * h k + a k) from
      Finset.prod_congr rfl fun k _ => add_comm _ _, Fintype.prod_add]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  rw [hcomm_prod]
  set allSub := (Finset.univ : Finset (Finset (Fin (n + 1))))
  have hterm_sing : ∀ r : Fin (n + 1),
      (∏ k ∈ ({r} : Finset (Fin (n + 1)))ᶜ, a k) *
        ∏ k ∈ ({r} : Finset (Fin (n + 1))), (t * h k) =
        t * (h r * ∏ k : Fin n, a (r.succAbove k)) := by
    intro r
    rw [Finset.prod_singleton]
    have hcompl : ({r} : Finset (Fin (n + 1)))ᶜ = Finset.univ.erase r := by
      ext x; simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ,
        and_true]
    have hprod_eq : ∏ k ∈ Finset.univ.erase r, a k = ∏ k : Fin n, a (r.succAbove k) :=
      Finset.prod_bij (fun k hk => predOfNe r k (Finset.mem_erase.mp hk).1)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => by
          have := congrArg r.succAbove heq; rwa [succAbove_predOfNe, succAbove_predOfNe] at this)
        (fun b _ => ⟨r.succAbove b, Finset.mem_erase.mpr ⟨r.succAbove_ne b, Finset.mem_univ _⟩,
          predOfNe_succAbove r b⟩)
        (fun k _ => by rw [succAbove_predOfNe])
    rw [hcompl, hprod_eq]; ring
  have hpart : allSub = allSub.filter (fun s => s.card = 0) ∪
      (allSub.filter (fun s => s.card = 1) ∪ allSub.filter (fun s => 2 ≤ s.card)) := by
    ext s; simp only [allSub, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      true_iff]; omega
  have hd1 : Disjoint (allSub.filter fun s => s.card = 0)
      (allSub.filter (fun s => s.card = 1) ∪ allSub.filter (fun s => 2 ≤ s.card)) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [Finset.mem_filter, Finset.mem_union] at h1 h2; rcases h2 with h2 | h2 <;> omega
  have hd2 : Disjoint (allSub.filter fun s => s.card = 1) (allSub.filter fun s => 2 ≤ s.card) := by
    rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have hsum0 : ∑ s ∈ allSub.filter (fun s => s.card = 0),
      (∏ k ∈ sᶜ, a k) * ∏ k ∈ s, (t * h k) = ∏ k : Fin (n + 1), a k := by
    have hc0 : allSub.filter (fun s => s.card = 0) = {∅} := by
      ext s; simp only [allSub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
        Finset.mem_singleton]
    rw [hc0, Finset.sum_singleton]; simp only [Finset.compl_empty, Finset.prod_empty, mul_one]
  have hsum1 : ∑ s ∈ allSub.filter (fun s => s.card = 1),
      (∏ k ∈ sᶜ, a k) * ∏ k ∈ s, (t * h k) =
      t * ∑ r : Fin (n + 1), h r * ∏ k : Fin n, a (r.succAbove k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun s hs => (Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2).choose)
      (fun _ _ => Finset.mem_univ _)
      (fun s₁ h₁ s₂ h₂ heq => by
        rw [(Finset.card_eq_one.mp (Finset.mem_filter.mp h₁).2).choose_spec,
          (Finset.card_eq_one.mp (Finset.mem_filter.mp h₂).2).choose_spec, heq])
      (fun r _ => ⟨{r}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton r⟩,
        Finset.singleton_injective
          (Finset.card_eq_one.mp (Finset.card_singleton r)).choose_spec.symm⟩)
      (fun s hs => by
        conv_lhs => rw [(Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2).choose_spec]
        exact hterm_sing _)
  change (∑ s ∈ allSub, (∏ k ∈ sᶜ, a k) * ∏ k ∈ s, (t * h k)) - _ - _ = _
  conv_lhs => rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, hsum0, hsum1]
  ring

/-- Quadratic remainder bound for the single-product directional perturbation
`t ↦ ∏ k, (a k + t * h k)` on `|t| ≤ 1`. -/
private theorem exists_prod_add_smul_remainder {n : ℕ} (a h : Fin (n + 1) → ℝ) :
    ∃ c : ℝ, ∀ t : ℝ, |t| ≤ 1 →
      |(∏ k : Fin (n + 1), (a k + t * h k)) - (∏ k : Fin (n + 1), a k) -
          t * ∑ r : Fin (n + 1), h r * ∏ k : Fin n, a (r.succAbove k)| ≤ c * t ^ 2 := by
  set M : ℝ := 1 + ∑ k : Fin (n + 1), (|a k| + |h k|)
  have hM_ge1 : 1 ≤ M := by
    have : 0 ≤ ∑ k : Fin (n + 1), (|a k| + |h k|) :=
      Finset.sum_nonneg fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have ha_le : ∀ k, |a k| ≤ M := fun k => by
    have h1 : |a k| ≤ |a k| + |h k| := le_add_of_nonneg_right (abs_nonneg _)
    have h2 := Finset.single_le_sum (f := fun r => |a r| + |h r|)
      (fun r _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
    linarith
  have hh_le : ∀ k, |h k| ≤ M := fun k => by
    have h1 : |h k| ≤ |a k| + |h k| := le_add_of_nonneg_left (abs_nonneg _)
    have h2 := Finset.single_le_sum (f := fun r => |a r| + |h r|)
      (fun r _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
    linarith
  have hprod_pow : ∀ (u : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℝ),
      (∀ k ∈ u, |f k| ≤ M) → ∏ k ∈ u, |f k| ≤ M ^ u.card := fun u f hf => by
    induction u using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.card_empty, pow_zero, le_refl]
    | @insert x u hx ih =>
      rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ']
      exact mul_le_mul (hf x (Finset.mem_insert_self x u))
        (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by linarith)
  refine ⟨(2 : ℝ) ^ (n + 1) * M ^ (n + 1), fun t ht => ?_⟩
  rw [prod_add_smul_split_tail]
  set allSub := (Finset.univ : Finset (Finset (Fin (n + 1))))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hbound_s : ∀ s ∈ allSub.filter (fun s => 2 ≤ s.card),
      |(∏ k ∈ sᶜ, a k) * ∏ k ∈ s, (t * h k)| ≤ M ^ (n + 1) * t ^ 2 := by
    intro s hs
    have hsc : 2 ≤ s.card := (Finset.mem_filter.mp hs).2
    rw [Finset.prod_mul_distrib, Finset.prod_const, abs_mul, abs_mul, abs_pow,
      Finset.abs_prod, Finset.abs_prod]
    have htpow : |t| ^ s.card ≤ t ^ 2 := by
      rw [show |t| ^ s.card = |t| ^ 2 * |t| ^ (s.card - 2) by rw [← pow_add, Nat.add_sub_of_le hsc],
        sq_abs]
      exact mul_le_of_le_one_right (sq_nonneg t) (pow_le_one₀ (abs_nonneg t) ht)
    have hcard_add : sᶜ.card + s.card = n + 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      exact Nat.sub_add_cancel (s.card_le_univ.trans_eq (Fintype.card_fin (n + 1)))
    calc (∏ k ∈ sᶜ, |a k|) * (|t| ^ s.card * ∏ k ∈ s, |h k|)
        = ((∏ k ∈ sᶜ, |a k|) * ∏ k ∈ s, |h k|) * |t| ^ s.card := by ring
      _ ≤ (M ^ sᶜ.card * M ^ s.card) * t ^ 2 :=
          mul_le_mul (mul_le_mul (hprod_pow sᶜ a fun k _ => ha_le k)
            (hprod_pow s h fun k _ => hh_le k) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
            (pow_nonneg (by linarith) _)) htpow (pow_nonneg (abs_nonneg t) _)
            (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
      _ = M ^ (n + 1) * t ^ 2 := by rw [← pow_add, hcard_add]
  have hcard : (allSub.filter (fun s => 2 ≤ s.card)).card ≤ 2 ^ (n + 1) :=
    (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin])
  calc ∑ s ∈ allSub.filter (fun s => 2 ≤ s.card), |(∏ k ∈ sᶜ, a k) * ∏ k ∈ s, (t * h k)|
      ≤ ∑ _s ∈ allSub.filter (fun s => 2 ≤ s.card), M ^ (n + 1) * t ^ 2 :=
        Finset.sum_le_sum hbound_s
    _ = ((allSub.filter (fun s => 2 ≤ s.card)).card : ℝ) * (M ^ (n + 1) * t ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (n + 1) * (M ^ (n + 1) * t ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (2 : ℝ) ^ (n + 1) * M ^ (n + 1) * t ^ 2 := by ring

/-- First-order directional derivative of `t ↦ (A + t • H).permanent` at `t = 0`:
`(A + t • H).permanent = A.permanent + t * ∑ i, ∑ j, H i j * P_{i,j} + t ^ 2 * R(t)`. -/
private theorem exists_permanent_add_smul_remainder {n : ℕ}
    (A H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ∃ C : ℝ, ∀ t : ℝ, |t| ≤ 1 →
      |(A + t • H).permanent - A.permanent -
          t * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            H i j * (A.submatrix i.succAbove j.succAbove).permanent| ≤ C * t ^ 2 := by
  choose cσ hcσ using fun σ : Equiv.Perm (Fin (n + 1)) =>
    exists_prod_add_smul_remainder (fun k => A (σ k) k) (fun k => H (σ k) k)
  refine ⟨∑ σ : Equiv.Perm (Fin (n + 1)), cσ σ, fun t ht => ?_⟩
  have hlin : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        H i j * (A.submatrix i.succAbove j.succAbove).permanent =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        ∑ r : Fin (n + 1), H (σ r) r * ∏ k : Fin n, A (σ (r.succAbove k)) (r.succAbove k) := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpart : (∑ σ : Equiv.Perm (Fin (n + 1)),
          H (σ j) j * ∏ k : Fin n, A (σ (j.succAbove k)) (j.succAbove k)) =
        ∑ i : Fin (n + 1), ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ j = i),
          H (σ j) j * ∏ k : Fin n, A (σ (j.succAbove k)) (j.succAbove k) :=
      (Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin (n + 1)) => σ j)
        (fun _ _ => Finset.mem_univ _) _).symm
    rw [hpart]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Matrix.permanent
    rw [Finset.mul_sum]
    symm
    refine sum_filter_perm_eq_sum_permFix j i _ _ fun σ hσj => ?_
    conv_lhs => rw [hσj]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Matrix.submatrix_apply]
    have hval : σ (j.succAbove k) = i.succAbove (permFixEquiv j i ⟨σ, hσj⟩ k) := by
      simp only [permFixEquiv, Equiv.coe_fn_mk, succAbove_predOfNe]
    rw [hval]
  rw [hlin, Matrix.permanent, Matrix.permanent, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hcσ σ t ht

/-- Farkas LP duality for minimizing a linear functional `∑ i j, B i j * P i j` over
`doublyStochastic ℝ (Fin m)`. -/
private theorem exists_dual_potentials_of_doublyStochastic_le {m : ℕ}
    (P : Matrix (Fin m) (Fin m) ℝ) (val : ℝ)
    (hmin : ∀ B ∈ doublyStochastic ℝ (Fin m), val ≤ ∑ i : Fin m, ∑ j : Fin m, B i j * P i j) :
    ∃ u v : Fin m → ℝ, (∀ i j, u i + v j ≤ P i j) ∧ val ≤ ∑ i, u i + ∑ j, v j := by
  let M : Matrix ((Fin m × Fin m) ⊕ Unit) (Fin m ⊕ Fin m) ℝ :=
    Matrix.of fun r c =>
      match r, c with
      | .inl (i, _), .inl i' => if i = i' then 1 else 0
      | .inl (_, j), .inr j' => if j = j' then 1 else 0
      | .inr (), _ => -1
  let b : (Fin m × Fin m) ⊕ Unit → ℝ := fun r =>
    match r with
    | .inl (i, j) => P i j
    | .inr () => -val
  have hfeas : ∃ x : Fin m ⊕ Fin m → ℝ, M *ᵥ x ≤ b := by
    refine (Matrix.exists_mulVec_le_iff M b).mpr fun y hy hyM => ?_
    set ym : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => y (.inl (i, j))
    set t : ℝ := y (.inr ())
    have hym_nn : ∀ i j, 0 ≤ ym i j := fun i j => hy (.inl (i, j))
    have ht_nn : 0 ≤ t := hy (.inr ())
    have hsum_ite : ∀ (f : Fin m → ℝ) (k : Fin m),
        (∑ a : Fin m, f a * if a = k then (1 : ℝ) else 0) = f k := by
      intro f k
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, mul_one]
      · intro a _ hak; simp only [hak, ↓reduceIte, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hrow : ∀ i : Fin m, ∑ j : Fin m, ym i j = t := by
      intro i
      have h := congrFun hyM (.inl i)
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_unique, M, Matrix.of_apply, Pi.zero_apply, mul_neg, mul_one] at h
      have hcollapse : (∑ a : Fin m, ∑ b : Fin m, y (.inl (a, b)) * if a = i then (1 : ℝ) else 0) =
          ∑ b : Fin m, ym i b :=
        Finset.sum_comm.trans
          (Finset.sum_congr rfl fun b _ => hsum_ite (fun a => y (.inl (a, b))) i)
      linarith
    have hcol : ∀ j : Fin m, ∑ i : Fin m, ym i j = t := fun j => by
      have h := congrFun hyM (.inr j)
      have h0 : (∑ a : Fin m, ∑ b : Fin m, ym a b * if b = j then (1 : ℝ) else 0) - t = 0 := by
        simpa only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Fintype.sum_unique, M, ym, t, Matrix.of_apply, Pi.zero_apply, mul_neg, mul_one,
          sub_eq_add_neg] using h
      have hcollapse : (∑ a : Fin m, ∑ b : Fin m, ym a b * if b = j then (1 : ℝ) else 0) =
          ∑ a : Fin m, ym a j :=
        Finset.sum_congr rfl fun a _ => hsum_ite (fun b => ym a b) j
      linarith
    have hdot : y ⬝ᵥ b = (∑ i : Fin m, ∑ j : Fin m, ym i j * P i j) - t * val := by
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
        b, ym, t, Matrix.of_apply, mul_neg]
      ring
    rw [hdot]
    rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
    · have hym0 : ∀ i j, ym i j = 0 := fun i j => by
        have hsum0 : ∑ k : Fin m, ym i k = 0 := (hrow i).trans ht0.symm
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hym_nn i k).mp hsum0 j
          (Finset.mem_univ j)
      simp only [hym0, zero_mul, Finset.sum_const_zero, ← ht0, sub_self, le_refl]
    · set B : Matrix (Fin m) (Fin m) ℝ := t⁻¹ • ym
      have hB_ds : B ∈ doublyStochastic ℝ (Fin m) := by
        rw [mem_doublyStochastic_iff_sum]
        refine ⟨fun i j => mul_nonneg (inv_nonneg.mpr ht_pos.le) (hym_nn i j), fun i => ?_,
          fun j => ?_⟩
        · simp only [B, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrow i,
            inv_mul_cancel₀ ht_pos.ne']
        · simp only [B, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hcol j,
            inv_mul_cancel₀ ht_pos.ne']
      have hB_le := hmin B hB_ds
      have hscale : ∑ i : Fin m, ∑ j : Fin m, B i j * P i j =
          t⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ym i j * P i j := by
        simp only [B, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [hscale, le_inv_mul_iff₀ ht_pos] at hB_le
      linarith
  obtain ⟨x, hx⟩ := hfeas
  refine ⟨fun i => x (.inl i), fun j => x (.inr j), fun i j => ?_, ?_⟩
  · have h := hx (.inl (i, j))
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, b, Matrix.of_apply] at h
    have hdelta : ∀ (f : Fin m → ℝ) (k : Fin m),
        (∑ k' : Fin m, (if k = k' then (1 : ℝ) else 0) * f k') = f k := by
      intro f k
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, one_mul]
      · intro k' _ hk'; simp only [hk'.symm, ↓reduceIte, zero_mul]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hdelta (fun i' => x (.inl i')) i, hdelta (fun j' => x (.inr j')) j] at h
    exact h
  · have h := hx (.inr ())
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, b, Matrix.of_apply, neg_mul,
      one_mul, Finset.sum_neg_distrib] at h
    linarith

/-- Strict binomial inequality for block-diagonal doubly stochastic matrices:
for `0 < k < m`, `m! / m ^ m < (k! / k ^ k) * ((m - k)! / (m - k) ^ (m - k))`. -/
private theorem factorial_div_pow_lt_mul_split {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    (m.factorial : ℝ) / (m : ℝ) ^ m <
      ((k.factorial : ℝ) / (k : ℝ) ^ k) *
        (((m - k).factorial : ℝ) / ((m - k : ℕ) : ℝ) ^ (m - k)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - k by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hbinom_nat : m.choose k * k ^ k * (m - k) ^ (m - k) < m ^ m := by
    have hsum : m ^ m = ∑ r ∈ Finset.range (m + 1), m.choose r * k ^ r * (m - k) ^ (m - r) := by
      have h := add_pow k (m - k) m
      rw [Nat.add_sub_of_le hkm.le] at h
      rw [h]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Nat.cast_id]
      ring
    rw [hsum]
    have hk_mem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have h0_mem : 0 ∈ (Finset.range (m + 1)).erase k :=
      Finset.mem_erase.mpr ⟨hk0.ne, Finset.mem_range.mpr (by omega)⟩
    have h0_pos : 0 < m.choose 0 * k ^ 0 * (m - k) ^ (m - 0) := by
      simp only [Nat.choose_zero_right, pow_zero, mul_one, one_mul, Nat.sub_zero]
      exact Nat.pow_pos (by omega)
    have herase : 0 < ∑ r ∈ (Finset.range (m + 1)).erase k,
        m.choose r * k ^ r * (m - k) ^ (m - r) :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, h0_mem, h0_pos⟩
    have hadd := Finset.add_sum_erase (Finset.range (m + 1))
      (fun r => m.choose r * k ^ r * (m - k) ^ (m - r)) hk_mem
    omega
  have hbinom_real :
      (m.choose k : ℝ) * (k : ℝ) ^ k * ((m - k : ℕ) : ℝ) ^ (m - k) < (m : ℝ) ^ m := by
    exact_mod_cast hbinom_nat
  have hch :
      (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm.le
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) * ((m - k).factorial : ℝ) :=
    mul_pos (by exact_mod_cast Nat.factorial_pos k) (by exact_mod_cast Nat.factorial_pos (m - k))
  have hmul : (m.factorial : ℝ) * ((k : ℝ) ^ k * ((m - k : ℕ) : ℝ) ^ (m - k)) <
      (m : ℝ) ^ m * ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
    have h1 := mul_lt_mul_of_pos_right hbinom_real hfac_pos
    have h2 : (m.choose k : ℝ) * (k : ℝ) ^ k * ((m - k : ℕ) : ℝ) ^ (m - k) *
          ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) =
        (m.factorial : ℝ) * ((k : ℝ) ^ k * ((m - k : ℕ) : ℝ) ^ (m - k)) := by
      rw [← hch]; ring
    linarith
  rw [div_mul_div_comm, div_lt_div_iff₀ (pow_pos hm_pos m)
    (mul_pos (pow_pos hk_pos k) (pow_pos hmk_pos (m - k)))]
  linarith

/-- Block-diagonal permanent factorization: if `A` vanishes off `(S × T) ∪ (Sᶜ × Tᶜ)` with
`S.card = T.card`, then `A.permanent` factors as the product of the two block permanents. -/
private theorem permanent_block_factor {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {S T : Finset (Fin m)} (hcard : S.card = T.card)
    (h1 : ∀ i ∈ S, ∀ j, j ∉ T → A i j = 0)
    (h2 : ∀ i, i ∉ S → ∀ j ∈ T, A i j = 0) :
    let eS : {i : Fin m // i ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let eT : {j : Fin m // j ∈ T} ≃ Fin S.card :=
      Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hcard.symm)
    let eSc : {i : Fin m // i ∉ S} ≃ Fin (m - S.card) :=
      Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])
    let eTc : {j : Fin m // j ∉ T} ≃ Fin (m - S.card) :=
      Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard])
    A.permanent =
      (A.submatrix (fun a => (eS.symm a).val) (fun b => (eT.symm b).val)).permanent *
        (A.submatrix (fun a => (eSc.symm a).val) (fun b => (eTc.symm b).val)).permanent := by
  intro eS eT eSc eTc
  let eRow : Fin S.card ⊕ Fin (m - S.card) ≃ Fin m :=
    (eS.symm.sumCongr eSc.symm).trans (Equiv.sumCompl (· ∈ S))
  let eCol : Fin S.card ⊕ Fin (m - S.card) ≃ Fin m :=
    (eT.symm.sumCongr eTc.symm).trans (Equiv.sumCompl (· ∈ T))
  have hblk : A.submatrix eRow eCol = Matrix.fromBlocks
      (A.submatrix (fun a => (eS.symm a).val) (fun b => (eT.symm b).val)) 0 0
      (A.submatrix (fun a => (eSc.symm a).val) (fun b => (eTc.symm b).val)) := by
    ext (a | a) (b | b)
    · rfl
    · exact h1 _ (eS.symm a).property _ (eTc.symm b).property
    · exact h2 _ (eSc.symm a).property _ (eT.symm b).property
    · rfl
  rw [← Matrix.permanent_submatrix_equiv_equiv eRow eCol A, hblk, Matrix.permanent_fromBlocks_zero]

/-- A permanent minimizer on `doublyStochastic ℝ (Fin (n + 1))` cannot decompose into two nonempty
disjoint doubly stochastic blocks. -/
private theorem not_block_diagonal_of_minimizer {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin (n + 1)))
    (hmin : ∀ B ∈ doublyStochastic ℝ (Fin (n + 1)), A.permanent ≤ B.permanent)
    {S T : Finset (Fin (n + 1))} (hS_ne : S.Nonempty) (hS_lt : S.card < n + 1)
    (h1 : ∀ i ∈ S, ∀ j, j ∉ T → A i j = 0)
    (h2 : ∀ i, i ∉ S → ∀ j ∈ T, A i j = 0) : False := by
  have hcard_eq : S.card = T.card := by
    have hsum_blk : ∀ (U V : Finset (Fin (n + 1))) (f : Fin (n + 1) → Fin (n + 1) → ℝ),
        (∀ a ∈ U, ∀ b, b ∉ V → f a b = 0) → (∀ a, ∑ b : Fin (n + 1), f a b = 1) →
        ∑ a ∈ U, ∑ b ∈ V, f a b = (U.card : ℝ) := by
      intro U V f hzero htot
      calc ∑ a ∈ U, ∑ b ∈ V, f a b
          = ∑ a ∈ U, ∑ b : Fin (n + 1), f a b :=
            Finset.sum_congr rfl fun a ha =>
              Finset.sum_subset (Finset.subset_univ V) fun b _ hb => hzero a ha b hb
        _ = ∑ _a ∈ U, (1 : ℝ) := Finset.sum_congr rfl fun a _ => htot a
        _ = (U.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum1 : ∑ i ∈ S, ∑ j ∈ T, A i j = (S.card : ℝ) :=
      hsum_blk S T A h1 (sum_row_of_mem_doublyStochastic hA)
    have hsum2 : ∑ i ∈ S, ∑ j ∈ T, A i j = (T.card : ℝ) :=
      Finset.sum_comm.trans (hsum_blk T S (fun j i => A i j) (fun j hj i hi => h2 i hi j hj)
        (sum_col_of_mem_doublyStochastic hA))
    exact_mod_cast hsum1.symm.trans hsum2
  set eS : {i : Fin (n + 1) // i ∈ S} ≃ Fin S.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe S)
  set eT : {j : Fin (n + 1) // j ∈ T} ≃ Fin S.card :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hcard_eq.symm)
  set eSc : {i : Fin (n + 1) // i ∉ S} ≃ Fin (n + 1 - S.card) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])
  set eTc : {j : Fin (n + 1) // j ∉ T} ≃ Fin (n + 1 - S.card) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard_eq])
  set B₁ := A.submatrix (fun a => (eS.symm a).val) (fun b => (eT.symm b).val)
  set B₂ := A.submatrix (fun a => (eSc.symm a).val) (fun b => (eTc.symm b).val)
  have hB₁_ds : B₁ ∈ doublyStochastic ℝ (Fin S.card) := by
    have hsum_mem : ∀ (U : Finset (Fin (n + 1))) (e : {x : Fin (n + 1) // x ∈ U} ≃ Fin S.card)
        (f : Fin (n + 1) → ℝ), ∑ b : Fin S.card, f (e.symm b).val = ∑ x ∈ U, f x := by
      intro U e f
      exact Finset.sum_bij (fun b _ => (e.symm b).val) (fun b _ => (e.symm b).property)
        (fun _ _ _ _ heq => e.symm.injective (Subtype.ext heq))
        (fun x hx => ⟨e ⟨x, hx⟩, Finset.mem_univ _, by simp only [Equiv.symm_apply_apply]⟩)
        (fun _ _ => rfl)
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun a b => nonneg_of_mem_doublyStochastic hA, fun a => ?_, fun b => ?_⟩
    · have hbij : ∑ b : Fin S.card, B₁ a b = ∑ j ∈ T, A (eS.symm a).val j :=
        hsum_mem T eT (fun j => A (eS.symm a).val j)
      rw [hbij, Finset.sum_subset (Finset.subset_univ T) fun j _ hj =>
        h1 _ (eS.symm a).property j hj]
      exact sum_row_of_mem_doublyStochastic hA _
    · have hbij : ∑ a : Fin S.card, B₁ a b = ∑ i ∈ S, A i (eT.symm b).val :=
        hsum_mem S eS (fun i => A i (eT.symm b).val)
      rw [hbij, Finset.sum_subset (Finset.subset_univ S) fun i _ hi =>
        h2 i hi _ (eT.symm b).property]
      exact sum_col_of_mem_doublyStochastic hA _
  have hB₂_ds : B₂ ∈ doublyStochastic ℝ (Fin (n + 1 - S.card)) := by
    have hsum_filt : ∀ {p : Fin (n + 1) → Prop} [DecidablePred p]
        (e : {x : Fin (n + 1) // p x} ≃ Fin (n + 1 - S.card)) (f : Fin (n + 1) → ℝ),
        ∑ b : Fin (n + 1 - S.card), f (e.symm b).val = ∑ x ∈ Finset.univ.filter p, f x := by
      intro p _ e f
      exact Finset.sum_bij (fun b _ => (e.symm b).val)
        (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.symm b).property⟩)
        (fun _ _ _ _ heq => e.symm.injective (Subtype.ext heq))
        (fun x hx => ⟨e ⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _,
          by simp only [Equiv.symm_apply_apply]⟩)
        (fun _ _ => rfl)
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun a b => nonneg_of_mem_doublyStochastic hA, fun a => ?_, fun b => ?_⟩
    · have hbij : ∑ b : Fin (n + 1 - S.card), B₂ a b =
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ T), A (eSc.symm a).val j :=
        hsum_filt eTc (fun j => A (eSc.symm a).val j)
      rw [hbij, Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
        have hjT : j ∈ T := by
          by_contra h
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        exact h2 _ (eSc.symm a).property j hjT]
      exact sum_row_of_mem_doublyStochastic hA _
    · have hbij : ∑ a : Fin (n + 1 - S.card), B₂ a b =
          ∑ i ∈ Finset.univ.filter (fun i => i ∉ S), A i (eTc.symm b).val :=
        hsum_filt eSc (fun i => A i (eTc.symm b).val)
      rw [hbij, Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
        have hiS : i ∈ S := by
          by_contra h
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        exact h1 i hiS _ (eTc.symm b).property]
      exact sum_col_of_mem_doublyStochastic hA _
  have hfact := permanent_block_factor hcard_eq h1 h2
  have h1_ge := Matrix.factorial_div_pow_le_permanent_fin hB₁_ds
  have h2_ge := Matrix.factorial_div_pow_le_permanent_fin hB₂_ds
  have hstrict := factorial_div_pow_lt_mul_split (Finset.card_pos.mpr hS_ne) hS_lt
  have hB₁_nn : 0 ≤ B₁.permanent :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => nonneg_of_mem_doublyStochastic hB₁_ds
  have hmul_le : ((S.card.factorial : ℝ) / (S.card : ℝ) ^ S.card) *
      (((n + 1 - S.card).factorial : ℝ) / ((n + 1 - S.card : ℕ) : ℝ) ^ (n + 1 - S.card)) ≤
      A.permanent := by
    rw [hfact]
    exact mul_le_mul h1_ge h2_ge (by positivity) hB₁_nn
  have hA_le_unif : A.permanent ≤ ((n + 1).factorial : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
    rw [← Matrix.permanent_uniformDoublyStochastic (n + 1)]
    exact hmin _ (Matrix.uniformDoublyStochastic_mem (Nat.succ_pos n))
  linarith

/-- Row-cofactor expansion summed over all rows gives
`∑ r, ∑ s, A r s * P_{r,s} = (n + 1) * perm A`. -/
private theorem sum_entry_mul_subpermanent {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
        A r s * (A.submatrix r.succAbove s.succAbove).permanent =
      ((n + 1 : ℕ) : ℝ) * A.permanent := by
  calc ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
          A r s * (A.submatrix r.succAbove s.succAbove).permanent
      = ∑ _r : Fin (n + 1), A.permanent :=
        Finset.sum_congr rfl fun r _ => (permanent_eq_sum_row_submatrix A r).symm
    _ = ((n + 1 : ℕ) : ℝ) * A.permanent := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- First-order KKT optimality for a permanent minimizer `A ∈ doublyStochastic ℝ (Fin (n + 1))`:
the subpermanent matrix `P_{r,s} = perm(A_{r,s})` satisfies `(n + 1) * perm A ≤ ⟨B, P⟩` for every
doubly stochastic `B`. -/
private theorem minimizer_kkt_subpermanent_le {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin (n + 1)))
    (hmin : ∀ B ∈ doublyStochastic ℝ (Fin (n + 1)), A.permanent ≤ B.permanent)
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hB : B ∈ doublyStochastic ℝ (Fin (n + 1))) :
    ((n + 1 : ℕ) : ℝ) * A.permanent ≤
      ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
        B r s * (A.submatrix r.succAbove s.succAbove).permanent := by
  set H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := B - A
  obtain ⟨C, hC⟩ := exists_permanent_add_smul_remainder A H
  set L : ℝ := ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
    H r s * (A.submatrix r.succAbove s.succAbove).permanent
  have hL_eq : L = (∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
        B r s * (A.submatrix r.succAbove s.succAbove).permanent) -
      ((n + 1 : ℕ) : ℝ) * A.permanent := by
    simp only [L, H, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
      sum_entry_mul_subpermanent A]
  suffices hL_nn : 0 ≤ L by linarith
  by_contra hL_neg
  push Not at hL_neg
  set t : ℝ := min 1 ((-L) / (2 * (|C| + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have hAt_ds : A + t • H ∈ doublyStochastic ℝ (Fin (n + 1)) := by
    have hconv : A + t • H = (1 - t) • A + t • B := by
      ext r s
      simp only [H, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [hconv]
    exact convex_doublyStochastic hA hB (by linarith) ht_pos.le (by ring)
  have hge := hmin (A + t • H) hAt_ds
  have hrem := hC t (by rw [abs_of_pos ht_pos]; exact ht_le1)
  have h1 : (A + t • H).permanent - A.permanent - t * L ≤ C * t ^ 2 := (abs_le.mp hrem).2
  have hC_le : C * t ^ 2 ≤ (|C| + 1) * t ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (sq_nonneg t)
  have hquad : (|C| + 1) * t ≤ (-L) / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 ((-L) / (2 * (|C| + 1))))
      (show (0 : ℝ) ≤ |C| + 1 by positivity)
    have hcancel : (|C| + 1) * ((-L) / (2 * (|C| + 1))) = (-L) / 2 := by
      have hne : |C| + 1 ≠ 0 := by positivity
      field_simp
    linarith
  have hquad2 : (|C| + 1) * t ^ 2 ≤ t * ((-L) / 2) := by
    calc (|C| + 1) * t ^ 2 = t * ((|C| + 1) * t) := by ring
      _ ≤ t * ((-L) / 2) := mul_le_mul_of_nonneg_left hquad ht_pos.le
  nlinarith

/-- If dual potentials `u, v` satisfy the row/column complementary-slackness identities for a
permanent minimizer `A`, then `u r + v s = A.permanent` for all `r, s`. -/
private theorem dual_potentials_sum_eq_permanent {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin (n + 1)))
    (hmin : ∀ B ∈ doublyStochastic ℝ (Fin (n + 1)), A.permanent ≤ B.permanent)
    {u v : Fin (n + 1) → ℝ}
    (hrow_eq : ∀ r : Fin (n + 1), u r + ∑ s : Fin (n + 1), A r s * v s = A.permanent)
    (hcol_eq : ∀ s : Fin (n + 1), (∑ r : Fin (n + 1), A r s * u r) + v s = A.permanent)
    (i j : Fin (n + 1)) : u i + v j = A.permanent := by
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  set α : ℝ := u r₀
  set β : ℝ := v s₀
  have hα_ge : ∀ r, u r ≤ α := fun r => hr₀ r (Finset.mem_univ r)
  have hβ_le : ∀ s, β ≤ v s := fun s => hs₀ s (Finset.mem_univ s)
  have hαβ_eq : α + β = A.permanent := by
    have h1 : β ≤ ∑ s : Fin (n + 1), A r₀ s * v s := by
      calc β = (∑ s : Fin (n + 1), A r₀ s) * β := by
            rw [sum_row_of_mem_doublyStochastic hA r₀, one_mul]
        _ = ∑ s : Fin (n + 1), A r₀ s * β := Finset.sum_mul _ _ _
        _ ≤ ∑ s : Fin (n + 1), A r₀ s * v s := Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (hβ_le s) (nonneg_of_mem_doublyStochastic hA)
    have h2 : ∑ r : Fin (n + 1), A r s₀ * u r ≤ α := by
      calc ∑ r : Fin (n + 1), A r s₀ * u r
          ≤ ∑ r : Fin (n + 1), A r s₀ * α := Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (hα_ge r) (nonneg_of_mem_doublyStochastic hA)
        _ = (∑ r : Fin (n + 1), A r s₀) * α := (Finset.sum_mul _ _ _).symm
        _ = α := by rw [sum_col_of_mem_doublyStochastic hA s₀, one_mul]
    linarith [hrow_eq r₀, hcol_eq s₀]
  set S : Finset (Fin (n + 1)) := Finset.univ.filter fun r => u r = α
  set T : Finset (Fin (n + 1)) := Finset.univ.filter fun s => v s = β
  have hblock1 : ∀ r ∈ S, ∀ s, s ∉ T → A r s = 0 := by
    intro r hr s hs
    have hur : u r = α := (Finset.mem_filter.mp hr).2
    have hvs : β < v s := lt_of_le_of_ne (hβ_le s) fun h =>
      hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h.symm⟩)
    have hsum0 : ∑ s' : Fin (n + 1), A r s' * (v s' - β) = 0 := by
      have h1 : ∑ s' : Fin (n + 1), A r s' * (v s' - β) =
          (∑ s' : Fin (n + 1), A r s' * v s') - β := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          sum_row_of_mem_doublyStochastic hA r, one_mul]
      linarith [hrow_eq r]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ =>
      mul_nonneg (nonneg_of_mem_doublyStochastic hA) (sub_nonneg.mpr (hβ_le s'))).mp hsum0 s
      (Finset.mem_univ s)
    exact (mul_eq_zero.mp h0).resolve_right (sub_pos.mpr hvs).ne'
  have hblock2 : ∀ r, r ∉ S → ∀ s ∈ T, A r s = 0 := by
    intro r hr s hs
    have hvs : v s = β := (Finset.mem_filter.mp hs).2
    have hur : u r < α := lt_of_le_of_ne (hα_ge r) fun h =>
      hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
    have hsum0 : ∑ r' : Fin (n + 1), A r' s * (α - u r') = 0 := by
      have h1 : ∑ r' : Fin (n + 1), A r' s * (α - u r') =
          α - ∑ r' : Fin (n + 1), A r' s * u r' := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          sum_col_of_mem_doublyStochastic hA s, one_mul]
      linarith [hcol_eq s]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ =>
      mul_nonneg (nonneg_of_mem_doublyStochastic hA) (sub_nonneg.mpr (hα_ge r'))).mp hsum0 r
      (Finset.mem_univ r)
    exact (mul_eq_zero.mp h0).resolve_right (sub_pos.mpr hur).ne'
  have hS_full : S = Finset.univ := by
    by_contra hne
    have hlt : S.card < n + 1 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hne⟩)
    have hS_ne : S.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, rfl⟩⟩
    exact not_block_diagonal_of_minimizer hA hmin hS_ne hlt hblock1 hblock2
  have hu_const : ∀ r : Fin (n + 1), u r = α := fun r => by
    have hrS : r ∈ S := hS_full.symm ▸ Finset.mem_univ r
    exact (Finset.mem_filter.mp hrS).2
  have hv_const : v j = A.permanent - α := by
    have h := hcol_eq j
    simp only [hu_const, ← Finset.sum_mul, sum_col_of_mem_doublyStochastic hA j, one_mul] at h
    linarith
  rw [hu_const i, hv_const]; ring

/-- **London's (1971) minimizer subpermanent theorem** on `doublyStochastic ℝ (Fin (n + 1))`:
every permanent minimizer `A` satisfies
`A.permanent ≤ (A.submatrix i.succAbove j.succAbove).permanent`
for all `i, j`, with equality whenever `0 < A i j`. -/
theorem london_permanent_le_subpermanent {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin (n + 1)))
    (hmin : ∀ B ∈ doublyStochastic ℝ (Fin (n + 1)), A.permanent ≤ B.permanent) (i j : Fin (n + 1)) :
    A.permanent ≤ (A.submatrix i.succAbove j.succAbove).permanent ∧
      (0 < A i j → (A.submatrix i.succAbove j.succAbove).permanent = A.permanent) := by
  set P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r s => (A.submatrix r.succAbove s.succAbove).permanent
  have hsum_A : ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), A r s * P r s =
      ((n + 1 : ℕ) : ℝ) * A.permanent := sum_entry_mul_subpermanent A
  obtain ⟨u, v, huv_le, huv_sum⟩ := exists_dual_potentials_of_doublyStochastic_le P
    (((n + 1 : ℕ) : ℝ) * A.permanent) (fun B hB => minimizer_kkt_subpermanent_le hA hmin hB)
  have hA_uv : ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), A r s * (u r + v s) =
      ∑ r : Fin (n + 1), u r + ∑ s : Fin (n + 1), v s := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hA r, one_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hA s, one_mul]
  have hslack0 : ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), A r s * (P r s - (u r + v s)) = 0 := by
    have hnn : 0 ≤ ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), A r s * (P r s - (u r + v s)) :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
        mul_nonneg (nonneg_of_mem_doublyStochastic hA) (sub_nonneg.mpr (huv_le r s))
    have hexp : ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), A r s * (P r s - (u r + v s)) =
        ((n + 1 : ℕ) : ℝ) * A.permanent - (∑ r, u r + ∑ s, v s) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hsum_A, hA_uv]
    linarith
  have hcs : ∀ r s : Fin (n + 1), A r s * P r s = A r s * (u r + v s) := by
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      Finset.sum_nonneg fun s _ =>
        mul_nonneg (nonneg_of_mem_doublyStochastic hA) (sub_nonneg.mpr (huv_le r s))).mp hslack0
    intro r s
    have hcol0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ =>
      mul_nonneg (nonneg_of_mem_doublyStochastic hA) (sub_nonneg.mpr (huv_le r s'))).mp
      (hrow0 r (Finset.mem_univ r)) s (Finset.mem_univ s)
    linarith
  have hrow_eq : ∀ r : Fin (n + 1), u r + ∑ s : Fin (n + 1), A r s * v s = A.permanent := by
    intro r
    have h1 := permanent_eq_sum_row_submatrix A r
    have h2 : ∑ s : Fin (n + 1), A r s * P r s = u r + ∑ s : Fin (n + 1), A r s * v s := by
      calc ∑ s : Fin (n + 1), A r s * P r s
          = ∑ s : Fin (n + 1), A r s * (u r + v s) := Finset.sum_congr rfl fun s _ => hcs r s
        _ = (∑ s : Fin (n + 1), A r s) * u r + ∑ s : Fin (n + 1), A r s * v s := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        _ = u r + ∑ s : Fin (n + 1), A r s * v s := by
            rw [sum_row_of_mem_doublyStochastic hA r, one_mul]
    dsimp only [P, Matrix.of_apply] at h2; linarith
  have hcol_eq : ∀ s : Fin (n + 1), (∑ r : Fin (n + 1), A r s * u r) + v s = A.permanent := by
    intro s
    have h1 := permanent_eq_sum_col_submatrix A s
    have h2 : ∑ r : Fin (n + 1), A r s * P r s = (∑ r : Fin (n + 1), A r s * u r) + v s := by
      calc ∑ r : Fin (n + 1), A r s * P r s
          = ∑ r : Fin (n + 1), A r s * (u r + v s) := Finset.sum_congr rfl fun r _ => hcs r s
        _ = (∑ r : Fin (n + 1), A r s * u r) + (∑ r : Fin (n + 1), A r s) * v s := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        _ = (∑ r : Fin (n + 1), A r s * u r) + v s := by
            rw [sum_col_of_mem_doublyStochastic hA s, one_mul]
    dsimp only [P, Matrix.of_apply] at h2; linarith
  have huv_eq := dual_potentials_sum_eq_permanent hA hmin hrow_eq hcol_eq i j
  refine ⟨huv_eq ▸ huv_le i j, fun hpos => ?_⟩
  have h := hcs i j; rw [huv_eq] at h; exact mul_left_cancel₀ hpos.ne' h

/-! ### Part 4: Egorychev–Falikman exact van der Waerden uniqueness -/

/-- Replace two distinct columns `j₁, j₂` of `A` with their average `(col j₁ + col j₂) / 2`. -/
private noncomputable def avgCols {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (j₁ j₂ : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if j = j₁ ∨ j = j₂ then (A i j₁ + A i j₂) / 2 else A i j

private theorem avgCols_mem_doublyStochastic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    avgCols A j₁ j₂ ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [avgCols, Matrix.of_apply]
    split_ifs
    · exact div_nonneg (add_nonneg (nonneg_of_mem_doublyStochastic hA)
        (nonneg_of_mem_doublyStochastic hA)) (by norm_num)
    · exact nonneg_of_mem_doublyStochastic hA
  · have hsplit : ∑ j : Fin n, avgCols A j₁ j₂ i j = ∑ j : Fin n, A i j := by
      have hpair : ({j₁, j₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hpair, ← Finset.sum_sdiff (s₁ := {j₁, j₂}) hpair]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hnot : ¬(j = j₁ ∨ j = j₂) := fun h => by
          have := (Finset.mem_sdiff.mp hj).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact this h
        simp only [avgCols, Matrix.of_apply, hnot, ↓reduceIte]
      · rw [Finset.sum_pair hne, Finset.sum_pair hne]
        simp only [avgCols, Matrix.of_apply, true_or, or_true, ↓reduceIte]
        ring
    rw [hsplit]
    exact sum_row_of_mem_doublyStochastic hA i
  · simp only [avgCols, Matrix.of_apply]
    split_ifs
    · rw [← Finset.sum_div, Finset.sum_add_distrib,
        sum_col_of_mem_doublyStochastic hA j₁, sum_col_of_mem_doublyStochastic hA j₂]
      norm_num
    · exact sum_col_of_mem_doublyStochastic hA j

/-- Extract the remaining `m` columns of an `(m + 2) × (m + 2)` matrix after deleting `j₁ ≠ j₂`,
together with an equivalence placing `j₁` at slot `m` and `j₂` at slot `m + 1`. -/
private theorem exists_colPerm_appendPair {m : ℕ} (j₁ j₂ : Fin (m + 2)) (hne : j₁ ≠ j₂) :
    ∃ (e : Equiv.Perm (Fin (m + 2))),
      e ⟨m, by omega⟩ = j₁ ∧ e ⟨m + 1, by omega⟩ = j₂ := by
  let S : Finset (Fin (m + 2)) := {j₁, j₂}
  have hcard : Fintype.card {j : Fin (m + 2) // j ∉ S} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_pair hne]
    omega
  let eRem : Fin m ≃ {j : Fin (m + 2) // j ∉ S} := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin (m + 2) → Fin (m + 2) := fun k =>
    if hk : k.val < m then (eRem ⟨k.val, hk⟩).val
    else if k.val = m then j₁
    else j₂
  have hinj : Function.Injective f := by
    intro a b hab
    simp only [f] at hab
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hfeq : (⟨a.val, ha⟩ : Fin m) = ⟨b.val, hb⟩ := eRem.injective (Subtype.ext hab)
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hfeq)
    · simp only [ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact False.elim ((eRem ⟨a.val, ha⟩).property (by simp only [S, hab, Finset.mem_insert,
          true_or]))
      · exact False.elim ((eRem ⟨a.val, ha⟩).property (by simp only [S, hab, Finset.mem_insert,
          Finset.mem_singleton, or_true]))
    · simp only [ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact False.elim ((eRem ⟨b.val, hb⟩).property (by simp only [S, ← hab, Finset.mem_insert,
          true_or]))
      · exact False.elim ((eRem ⟨b.val, hb⟩).property (by simp only [S, ← hab, Finset.mem_insert,
          Finset.mem_singleton, or_true]))
    · simp only [ha, hb, ↓reduceDIte] at hab
      have ha_lt := a.isLt; have hb_lt := b.isLt
      split_ifs at hab with ham hbm hbm
      · exact Fin.ext (by omega)
      · exact False.elim (hne hab)
      · exact False.elim (hne hab.symm)
      · exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩), ?_, ?_⟩
  · simp only [Equiv.ofBijective_apply, f, lt_irrefl, ↓reduceDIte, ↓reduceIte]
  · simp only [Equiv.ofBijective_apply, f, show ¬(m + 1 < m) by omega,
      show m + 1 ≠ m by omega, ↓reduceDIte, ↓reduceIte]

/-- Repeating column `j₁` in place of column `j₂` of a permanent minimizer `A` cannot decrease the
permanent, by expanding along the replaced column and applying London's subpermanent inequality. -/
private theorem minimizer_perm_repeat_col_ge {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin (m + 2)))
    (hmin : ∀ B ∈ doublyStochastic ℝ (Fin (m + 2)), A.permanent ≤ B.permanent)
    {j₁ j₂ : Fin (m + 2)} {e : Equiv.Perm (Fin (m + 2))}
    (he1 : e ⟨m, by omega⟩ = j₁) (he2 : e ⟨m + 1, by omega⟩ = j₂) :
    let c : Fin m → Fin (m + 2) → ℝ := fun r i => A i (e ⟨r.val, by omega⟩)
    A.permanent ≤
      (Matrix.of fun i j => appendPair c (fun i => A i j₁) (fun i => A i j₁) j i).permanent := by
  intro c
  set a : Fin (m + 2) → ℝ := fun i => A i j₁
  set M1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Matrix.of fun i j => appendPair c a a j i
  rw [permanent_eq_sum_col_submatrix M1 ⟨m + 1, by omega⟩]
  have hcol_sub : ∀ i : Fin (m + 2),
      (M1.submatrix i.succAbove (⟨m + 1, by omega⟩ : Fin (m + 2)).succAbove).permanent =
        (A.submatrix i.succAbove j₂.succAbove).permanent := by
    intro i
    have hM1_eq : M1.submatrix i.succAbove (⟨m + 1, by omega⟩ : Fin (m + 2)).succAbove =
        (A.submatrix i.succAbove j₂.succAbove).submatrix id
          (permFixEquiv ⟨m + 1, by omega⟩ j₂ ⟨e, he2⟩) := by
      ext r s
      simp only [Matrix.submatrix_apply, id_eq, M1, Matrix.of_apply]
      have hval : j₂.succAbove (permFixEquiv ⟨m + 1, by omega⟩ j₂ ⟨e, he2⟩ s) =
          e ((⟨m + 1, by omega⟩ : Fin (m + 2)).succAbove s) := by
        simp only [permFixEquiv, Equiv.coe_fn_mk, succAbove_predOfNe]
      rw [hval]
      have hs_lt : ((⟨m + 1, by omega⟩ : Fin (m + 2)).succAbove s).val < m + 1 := by
        rw [show (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from Fin.ext rfl,
          Fin.succAbove_last]
        exact s.isLt
      simp only [appendPair, c, a]
      split_ifs with h1 h2
      · rfl
      · rw [show (⟨m + 1, by omega⟩ : Fin (m + 2)).succAbove s = ⟨m, by omega⟩ from
          Fin.ext (by dsimp only; omega), he1]
      · omega
    rw [hM1_eq]
    exact Matrix.permanent_permute_rows _ _
  calc A.permanent
      = (∑ i : Fin (m + 2), A i j₁) * A.permanent := by
        rw [sum_col_of_mem_doublyStochastic hA j₁, one_mul]
    _ = ∑ i : Fin (m + 2), A i j₁ * A.permanent := Finset.sum_mul _ _ _
    _ ≤ ∑ i : Fin (m + 2), M1 i ⟨m + 1, by omega⟩ *
          (M1.submatrix i.succAbove (⟨m + 1, by omega⟩ : Fin (m + 2)).succAbove).permanent := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hcol_sub i, show M1 i ⟨m + 1, by omega⟩ = A i j₁ by
          simp only [M1, Matrix.of_apply, appendPair, a, show ¬(m + 1 < m) by omega,
            show m + 1 ≠ m by omega, ↓reduceDIte, ↓reduceIte]]
        exact mul_le_mul_of_nonneg_left (london_permanent_le_subpermanent hA hmin i j₂).1
          (nonneg_of_mem_doublyStochastic hA)

/-- Multilinearity of the permanent in columns `j₁, j₂`: if repeating either column leaves the
permanent equal to `A.permanent`, then averaging columns `j₁` and `j₂` preserves `A.permanent`. -/
private theorem avgCols_permanent_eq_of_repeat_eq {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} {j₁ j₂ : Fin (m + 2)}
    {e : Equiv.Perm (Fin (m + 2))} (he1 : e ⟨m, by omega⟩ = j₁) (he2 : e ⟨m + 1, by omega⟩ = j₂)
    (hAA_eq : (Matrix.of fun i j =>
      appendPair (fun r i => A i (e ⟨r.val, by omega⟩)) (fun i => A i j₁)
        (fun i => A i j₁) j i).permanent = A.permanent)
    (hBB_eq : (Matrix.of fun i j =>
      appendPair (fun r i => A i (e ⟨r.val, by omega⟩)) (fun i => A i j₂)
        (fun i => A i j₂) j i).permanent = A.permanent)
    (hAB : (Matrix.of fun i j =>
      appendPair (fun r i => A i (e ⟨r.val, by omega⟩)) (fun i => A i j₁)
        (fun i => A i j₂) j i).permanent = A.permanent) :
    (avgCols A j₁ j₂).permanent = A.permanent := by
  set c : Fin m → Fin (m + 2) → ℝ := fun r i => A i (e ⟨r.val, by omega⟩)
  set a : Fin (m + 2) → ℝ := fun i => A i j₁
  set b : Fin (m + 2) → ℝ := fun i => A i j₂
  set Q : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := fun r => Matrix.diagonal (c r)
  set Da : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Matrix.diagonal a
  set Db : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Matrix.diagonal b
  have hdiag : ∀ x y : Fin (m + 2) → ℝ,
      mixedDiscriminant (appendPair Q (Matrix.diagonal x) (Matrix.diagonal y)) =
        (Matrix.of fun i j => appendPair c x y j i).permanent := fun x y => by
    rw [← mixedDiscriminant_diagonal]
    congr 1; ext j r s; simp only [Q, appendPair, Matrix.of_apply]; split_ifs <;> rfl
  have havg_perm : (avgCols A j₁ j₂).permanent =
      (Matrix.of fun i j => appendPair c ((1 / 2 : ℝ) • (a + b))
        ((1 / 2 : ℝ) • (a + b)) j i).permanent := by
    have heq : (Matrix.of fun i j => appendPair c ((1 / 2 : ℝ) • (a + b))
        ((1 / 2 : ℝ) • (a + b)) j i) = (avgCols A j₁ j₂).submatrix id e := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, avgCols, appendPair, c, a, b]
      split_ifs with h1 h2 h3 h4 h5
      · exfalso
        have hj_ne1 : e j ≠ j₁ := fun h => by
          have := congrArg Fin.val (e.injective (h.trans he1.symm)); dsimp only at this; omega
        have hj_ne2 : e j ≠ j₂ := fun h => by
          have := congrArg Fin.val (e.injective (h.trans he2.symm)); dsimp only at this; omega
        rcases h2 with h | h
        · exact hj_ne1 h
        · exact hj_ne2 h
      · rfl
      · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
      · exfalso; exact h4 (Or.inl (by rw [show j = ⟨m, by omega⟩ from Fin.ext h3, he1]))
      · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
      · exfalso
        have hj : j = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
        exact h5 (Or.inr (by rw [hj, he2]))
    rw [heq]; exact (Matrix.permanent_permute_rows e (avgCols A j₁ j₂)).symm
  rw [havg_perm, ← hdiag]
  have hDm : Matrix.diagonal ((1 / 2 : ℝ) • (a + b)) = (1 / 2 : ℝ) • (Da + Db) := by
    ext r s
    simp only [Da, Db, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.add_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    split_ifs <;> [rfl; ring]
  rw [hDm]
  have hsc1 := mixedDiscriminant_update_smul
    (appendPair Q (Da + Db) ((1 / 2 : ℝ) • (Da + Db))) ⟨m, by omega⟩ (Da + Db) (1 / 2)
  rw [appendPair_update_left, appendPair_update_left] at hsc1
  rw [hsc1, mixedDiscriminant_appendPair_comm]
  have hsc2 := mixedDiscriminant_update_smul
    (appendPair Q (Da + Db) (Da + Db)) ⟨m, by omega⟩ (Da + Db) (1 / 2)
  rw [appendPair_update_left, appendPair_update_left] at hsc2
  have hadd := mixedDiscriminant_appendPair_add_smul_both Q Da Db 1
  rw [one_smul] at hadd
  rw [hsc2, hadd, hdiag a a, hdiag a b, hdiag b b, hAA_eq, hAB, hBB_eq]; ring

/-- Replacing two columns `j₁ ≠ j₂` of a permanent minimizer `A` by their average preserves the
minimizer property AND witnesses exact Alexandrov–Fenchel equality on `(c, col j₁, col j₂)`. -/
private theorem minimizer_avgCols_and_af_eq {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin (m + 2)))
    (hmin : ∀ B ∈ doublyStochastic ℝ (Fin (m + 2)), A.permanent ≤ B.permanent)
    {j₁ j₂ : Fin (m + 2)} (hne : j₁ ≠ j₂) :
    (avgCols A j₁ j₂).permanent = A.permanent ∧
      ∀ (e : Equiv.Perm (Fin (m + 2))),
        e ⟨m, by omega⟩ = j₁ → e ⟨m + 1, by omega⟩ = j₂ →
        let c : Fin m → Fin (m + 2) → ℝ := fun r i => A i (e ⟨r.val, by omega⟩)
        (Matrix.of fun i j => appendPair c (fun i => A i j₁) (fun i => A i j₁) j i).permanent *
            (Matrix.of fun i j => appendPair c (fun i => A i j₂) (fun i => A i j₂) j i).permanent =
          (Matrix.of fun i j =>
            appendPair c (fun i => A i j₁) (fun i => A i j₂) j i).permanent ^ 2 := by
  have hA_pos : 0 < A.permanent :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast Nat.factorial_pos (m + 2)) (by positivity))
      (Matrix.factorial_div_pow_le_permanent_fin hA)
  have hcore : ∀ (e : Equiv.Perm (Fin (m + 2))),
      e ⟨m, by omega⟩ = j₁ → e ⟨m + 1, by omega⟩ = j₂ →
      let c : Fin m → Fin (m + 2) → ℝ := fun r i => A i (e ⟨r.val, by omega⟩)
      let a : Fin (m + 2) → ℝ := fun i => A i j₁
      let b : Fin (m + 2) → ℝ := fun i => A i j₂
      (Matrix.of fun i j => appendPair c a a j i).permanent = A.permanent ∧
      (Matrix.of fun i j => appendPair c b b j i).permanent = A.permanent ∧
      (Matrix.of fun i j => appendPair c a b j i).permanent = A.permanent ∧
      (avgCols A j₁ j₂).permanent = A.permanent := by
    intro e he1 he2 c a b
    have hAB : (Matrix.of fun i j => appendPair c a b j i).permanent = A.permanent := by
      have heq : (Matrix.of fun i j => appendPair c a b j i) = A.submatrix id e := by
        ext i j
        simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, appendPair, c, a, b]
        split_ifs with h1 h2
        · rfl
        · rw [show j = ⟨m, by omega⟩ from Fin.ext h2, he1]
        · rw [show j = ⟨m + 1, by omega⟩ from Fin.ext (by dsimp only; have := j.isLt; omega), he2]
      rw [heq]; exact Matrix.permanent_permute_rows e A
    have hAA_ge := minimizer_perm_repeat_col_ge hA hmin he1 he2
    have hBB_ge : A.permanent ≤ (Matrix.of fun i j => appendPair c b b j i).permanent := by
      set e' : Equiv.Perm (Fin (m + 2)) :=
        e * Equiv.swap (⟨m, by omega⟩ : Fin (m + 2)) ⟨m + 1, by omega⟩
      have he'1 : e' ⟨m, by omega⟩ = j₂ := by simp only [e', Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, he2]
      have he'2 : e' ⟨m + 1, by omega⟩ = j₁ := by simp only [e', Equiv.Perm.mul_apply,
        Equiv.swap_apply_right, he1]
      have hc' : (fun (r : Fin m) (i : Fin (m + 2)) => A i (e' ⟨r.val, by omega⟩)) = c := by
        funext r i
        have h1 : (⟨r.val, by omega⟩ : Fin (m + 2)) ≠ ⟨m, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have h2 : (⟨r.val, by omega⟩ : Fin (m + 2)) ≠ ⟨m + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp only [e', c, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
      simpa only [hc'] using minimizer_perm_repeat_col_ge hA hmin he'1 he'2
    have haf := Matrix.permanent_alexandrov_fenchel (b := b) c
      (fun r i => nonneg_of_mem_doublyStochastic hA) a
      (fun i => nonneg_of_mem_doublyStochastic hA)
    simp only [← appendPair_eq_snoc] at haf
    rw [hAB] at haf
    have hAA_eq : (Matrix.of fun i j => appendPair c a a j i).permanent = A.permanent := by
      nlinarith
    have hBB_eq : (Matrix.of fun i j => appendPair c b b j i).permanent = A.permanent := by
      nlinarith
    exact ⟨hAA_eq, hBB_eq, hAB, avgCols_permanent_eq_of_repeat_eq he1 he2 hAA_eq hBB_eq hAB⟩
  obtain ⟨e₀, he₀1, he₀2⟩ := exists_colPerm_appendPair j₁ j₂ hne
  refine ⟨(hcore e₀ he₀1 he₀2).2.2.2, fun e he1 he2 => ?_⟩
  obtain ⟨hAA, hBB, hAB, _⟩ := hcore e he1 he2
  dsimp only; rw [hAA, hBB, hAB, sq]

/-- Base `2 × 2` van der Waerden uniqueness. -/
private theorem permanent_eq_factorial_div_pow_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 2))
    (hperm : A.permanent = ((2 : ℕ).factorial : ℝ) / ((2 : ℕ) : ℝ) ^ 2) :
    A = Matrix.of fun _ _ : Fin 2 => (1 : ℝ) / ((2 : ℕ) : ℝ) := by
  have hr0 := sum_row_of_mem_doublyStochastic hA 0
  have hr1 := sum_row_of_mem_doublyStochastic hA 1
  have hc0 := sum_col_of_mem_doublyStochastic hA 0
  simp only [Fin.sum_univ_two] at hr0 hr1 hc0
  have hp2 : A.permanent = A 0 0 * A 1 1 + A 1 0 * A 0 1 := by
    unfold Matrix.permanent
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    simp only [Fin.prod_univ_two, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
  rw [hp2] at hperm
  have hval : ((Nat.factorial 2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ 2 = 1 / 2 := by norm_num
  rw [hval] at hperm
  have ha10 : A 1 0 = 1 - A 0 0 := by linarith
  have ha01 : A 0 1 = 1 - A 0 0 := by linarith
  have ha11 : A 1 1 = A 0 0 := by linarith
  have hsq : (A 0 0 - 1 / 2) ^ 2 = 0 := by rw [ha10, ha01, ha11] at hperm; nlinarith
  have ha00 : A 0 0 = 1 / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Nat.cast_ofNat]
  · change A 0 0 = 1 / 2; exact ha00
  · change A 0 1 = 1 / 2; linarith
  · change A 1 0 = 1 / 2; linarith
  · change A 1 1 = 1 / 2; linarith

/-- Every entry of a permanent minimizer of size `m + 3 ≥ 3` is strictly less than `1`. -/
private theorem minimizer_entry_lt_one {m : ℕ} {A : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin (m + 3)))
    (hA_min : ∀ C ∈ doublyStochastic ℝ (Fin (m + 3)), A.permanent ≤ C.permanent)
    (i j : Fin (m + 3)) : A i j < 1 := by
  have hle : A i j ≤ 1 := by
    have hsum := sum_row_of_mem_doublyStochastic hA i
    have hsingle := Finset.single_le_sum (f := fun k => A i k)
      (fun _ _ => nonneg_of_mem_doublyStochastic hA) (Finset.mem_univ j)
    linarith
  refine lt_of_le_of_ne hle fun heq => ?_
  have hrow0 : ∀ k, k ≠ j → A i k = 0 := by
    intro k hkj
    have hsum := sum_row_of_mem_doublyStochastic hA i
    have hsub : ∑ k' ∈ Finset.univ.erase j, A i k' = 0 := by
      have := Finset.add_sum_erase Finset.univ (fun k' => A i k') (Finset.mem_univ j); linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => nonneg_of_mem_doublyStochastic hA).mp hsub k
      (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
  have hcol0 : ∀ r, r ≠ i → A r j = 0 := by
    intro r hri
    have hsum := sum_col_of_mem_doublyStochastic hA j
    have hsub : ∑ r' ∈ Finset.univ.erase i, A r' j = 0 := by
      have := Finset.add_sum_erase Finset.univ (fun r' => A r' j) (Finset.mem_univ i); linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => nonneg_of_mem_doublyStochastic hA).mp hsub r
      (Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩)
  exact not_block_diagonal_of_minimizer hA hA_min (S := {i}) (T := {j})
    (Finset.singleton_nonempty i) (by simp only [Finset.card_singleton]; omega)
    (fun r hr k hk => hrow0 k (by simpa only [Finset.mem_singleton] using hk) |> fun h =>
      (Finset.mem_singleton.mp hr).symm ▸ h)
    (fun r hr k hk => hcol0 r (by simpa only [Finset.mem_singleton] using hr) |> fun h =>
      (Finset.mem_singleton.mp hk).symm ▸ h)

/-- Single column-averaging step among columns `j₀.succAbove` preserving doubly stochasticity,
the minimum permanent, and column `j₀`. -/
private theorem minimizer_avgStep_other_cols {m : ℕ}
    {A B : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ} (j₀ : Fin (m + 3))
    (hB_ds : B ∈ doublyStochastic ℝ (Fin (m + 3)))
    (hB_min : ∀ C ∈ doublyStochastic ℝ (Fin (m + 3)), B.permanent ≤ C.permanent)
    (hB_perm : B.permanent = A.permanent) (hB_j0 : ∀ i, B i j₀ = A i j₀)
    {u v : Fin (m + 2)} (huv : u ≠ v) :
    let cols : Fin (m + 2) → Fin (m + 3) := j₀.succAbove
    let B' := avgCols B (cols u) (cols v)
    B' ∈ doublyStochastic ℝ (Fin (m + 3)) ∧
      B'.permanent = A.permanent ∧
      (∀ i, B' i j₀ = A i j₀) ∧
      (∀ i, B' i (cols u) = (B i (cols u) + B i (cols v)) / 2) ∧
      (∀ i, B' i (cols v) = (B i (cols u) + B i (cols v)) / 2) ∧
      (∀ i (r : Fin (m + 2)), r ≠ u → r ≠ v → B' i (cols r) = B i (cols r)) := by
  intro cols B'
  have hne_c : cols u ≠ cols v := fun h => huv (j₀.succAbove_right_injective h)
  refine ⟨avgCols_mem_doublyStochastic hB_ds hne_c,
    (minimizer_avgCols_and_af_eq hB_ds hB_min hne_c).1.trans hB_perm,
    fun i => ?_, fun i => ?_, fun i => ?_, fun i r hru hrv => ?_⟩
  · have hnot : ¬(j₀ = cols u ∨ j₀ = cols v) := by
      rintro (h | h) <;> exact j₀.succAbove_ne _ h.symm
    simp only [B', avgCols, Matrix.of_apply, hnot, ↓reduceIte, hB_j0 i]
  · simp only [B', avgCols, Matrix.of_apply, true_or, ↓reduceIte]
  · simp only [B', avgCols, Matrix.of_apply, or_true, ↓reduceIte]
  · have hnot : ¬(cols r = cols u ∨ cols r = cols v) := by
      rintro (h | h)
      · exact hru (j₀.succAbove_right_injective h)
      · exact hrv (j₀.succAbove_right_injective h)
    simp only [B', avgCols, Matrix.of_apply, hnot, ↓reduceIte]

/-- Any doubly stochastic matrix attaining `n! / n^n` minimizes the permanent on
`doublyStochastic`. -/
private theorem minimizer_of_permanent_eq {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hperm : B.permanent = (n.factorial : ℝ) / (n : ℝ) ^ n) :
    ∀ C ∈ doublyStochastic ℝ (Fin n), B.permanent ≤ C.permanent := fun _ hC => by
  rw [hperm]; exact Matrix.factorial_div_pow_le_permanent_fin hC

/-- Forward sweep averaging columns `0..t` among `j₀.succAbove` to accumulate all positive entries
into column `t` while keeping column `j₀` and the minimum permanent unchanged. -/
private theorem minimizer_sweep1_pos {m : ℕ} {A : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin (m + 3)))
    (hperm : A.permanent = ((m + 3).factorial : ℝ) / ((m + 3 : ℕ) : ℝ) ^ (m + 3))
    (j₀ : Fin (m + 3)) (t : ℕ) (ht : t ≤ m + 1) :
    ∃ B ∈ doublyStochastic ℝ (Fin (m + 3)),
      B.permanent = A.permanent ∧
      (∀ i, B i j₀ = A i j₀) ∧
      (∀ i, ∀ r : Fin (m + 2), r.val ≤ t → 0 < A i (j₀.succAbove r) →
        0 < B i (j₀.succAbove ⟨t, by omega⟩)) ∧
      (∀ i, ∀ r : Fin (m + 2), t < r.val → B i (j₀.succAbove r) = A i (j₀.succAbove r)) := by
  induction t with
  | zero =>
    refine ⟨A, hA, rfl, fun _ => rfl, fun i r hr hpos => ?_, fun _ _ _ => rfl⟩
    rwa [show r = ⟨0, by omega⟩ from Fin.ext (by dsimp only; omega)] at hpos
  | succ t ih =>
    obtain ⟨B, hB_ds, hB_perm, hB_j0, hB_pos, hB_rest⟩ := ih (by omega)
    obtain ⟨hds', hperm', hj0', _, hv', hoth'⟩ := minimizer_avgStep_other_cols j₀ hB_ds
      (minimizer_of_permanent_eq (hB_perm.trans hperm)) hB_perm hB_j0
      (show (⟨t, by omega⟩ : Fin (m + 2)) ≠ ⟨t + 1, by omega⟩ from
        fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    refine ⟨avgCols B (j₀.succAbove ⟨t, by omega⟩) (j₀.succAbove ⟨t + 1, by omega⟩),
      hds', hperm', hj0', fun i r hr hpos => ?_, fun i r hr => ?_⟩
    · rw [hv' i]
      by_cases hrt : r.val ≤ t
      · linarith [hB_pos i r hrt hpos,
          nonneg_of_mem_doublyStochastic hB_ds (i := i) (j := j₀.succAbove ⟨t + 1, by omega⟩)]
      · have hreq : r = ⟨t + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have h2 : 0 < B i (j₀.succAbove ⟨t + 1, by omega⟩) := by
          rw [hB_rest i ⟨t + 1, by omega⟩ (by omega), ← hreq]; exact hpos
        linarith [nonneg_of_mem_doublyStochastic hB_ds (i := i) (j := j₀.succAbove ⟨t, by omega⟩)]
    · rw [hoth' i r (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]
      exact hB_rest i r (by omega)

/-- Second sweep averaging the strictly positive column `j₀.succAbove (m + 1)` with columns `0..t-1`
so that every column outside `j₀` becomes strictly positive. -/
private theorem minimizer_sweep2_pos {m : ℕ} {A B₁ : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ}
    (hperm : A.permanent = ((m + 3).factorial : ℝ) / ((m + 3 : ℕ) : ℝ) ^ (m + 3))
    (j₀ : Fin (m + 3)) (hB₁_ds : B₁ ∈ doublyStochastic ℝ (Fin (m + 3)))
    (hB₁_perm : B₁.permanent = A.permanent) (hB₁_j0 : ∀ i, B₁ i j₀ = A i j₀)
    (hB₁_last : ∀ i : Fin (m + 3), 0 < B₁ i (j₀.succAbove ⟨m + 1, by omega⟩))
    (t : ℕ) (ht : t ≤ m + 1) :
    ∃ B ∈ doublyStochastic ℝ (Fin (m + 3)),
      B.permanent = A.permanent ∧
      (∀ i, B i j₀ = A i j₀) ∧
      (∀ i, 0 < B i (j₀.succAbove ⟨m + 1, by omega⟩)) ∧
      (∀ i, ∀ r : Fin (m + 2), r.val < t → 0 < B i (j₀.succAbove r)) := by
  induction t with
  | zero =>
    exact ⟨B₁, hB₁_ds, hB₁_perm, hB₁_j0, hB₁_last, fun _ _ hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ t ih =>
    obtain ⟨B, hB_ds, hB_perm, hB_j0, hB_last, hB_prev⟩ := ih (by omega)
    obtain ⟨hds', hperm', hj0', hu', hv', hoth'⟩ := minimizer_avgStep_other_cols j₀ hB_ds
      (minimizer_of_permanent_eq (hB_perm.trans hperm)) hB_perm hB_j0
      (show (⟨t, by omega⟩ : Fin (m + 2)) ≠ ⟨m + 1, by omega⟩ from
        fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    refine ⟨avgCols B (j₀.succAbove ⟨t, by omega⟩) (j₀.succAbove ⟨m + 1, by omega⟩),
      hds', hperm', hj0', fun i => ?_, fun i r hr => ?_⟩
    · rw [hv' i]
      linarith [nonneg_of_mem_doublyStochastic hB_ds (i := i) (j := j₀.succAbove ⟨t, by omega⟩),
        hB_last i]
    · by_cases hrt : r.val < t
      · rw [hoth' i r (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]
        exact hB_prev i r hrt
      · rw [show r = ⟨t, by omega⟩ from Fin.ext (by dsimp only; omega), hu' i]
        linarith [nonneg_of_mem_doublyStochastic hB_ds (i := i) (j := j₀.succAbove ⟨t, by omega⟩),
          hB_last i]

/-- Every entry of a van der Waerden minimizer of size `m + 3 ≥ 3` is strictly positive. -/
private theorem minimizer_entry_pos_of_three_le {m : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin (m + 3)))
    (hperm : A.permanent = ((m + 3).factorial : ℝ) / ((m + 3 : ℕ) : ℝ) ^ (m + 3))
    (i₀ j₀ : Fin (m + 3)) : 0 < A i₀ j₀ := by
  have hA_min := minimizer_of_permanent_eq hperm
  obtain ⟨B₁, hB₁_ds, hB₁_perm, hB₁_j0, hB₁_pos, _⟩ :=
    minimizer_sweep1_pos hA hperm j₀ (m + 1) le_rfl
  have hB₁_last_pos : ∀ i : Fin (m + 3), 0 < B₁ i (j₀.succAbove ⟨m + 1, by omega⟩) := by
    intro i
    have hsum_rem : 0 < ∑ r : Fin (m + 2), A i (j₀.succAbove r) := by
      have h := Fin.sum_univ_succAbove (fun j => A i j) j₀
      rw [sum_row_of_mem_doublyStochastic hA i] at h
      linarith [minimizer_entry_lt_one hA hA_min i j₀]
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_rem.ne'
    exact hB₁_pos i r (by have := r.isLt; omega)
      (lt_of_le_of_ne (nonneg_of_mem_doublyStochastic hA) hr.symm)
  obtain ⟨B, hB_ds, hB_perm, hB_j0, hB_last, hB_prev⟩ :=
    minimizer_sweep2_pos hperm j₀ hB₁_ds hB₁_perm hB₁_j0 hB₁_last_pos (m + 1) le_rfl
  have hB_pos_other : ∀ i : Fin (m + 3), ∀ j : Fin (m + 3), j ≠ j₀ → 0 < B i j := by
    intro i j hne
    rw [(succAbove_predOfNe j₀ j hne).symm]
    set r := predOfNe j₀ j hne
    by_cases hr : r.val < m + 1
    · exact hB_prev i r hr
    · rw [show r = ⟨m + 1, by omega⟩ from Fin.ext (by have := r.isLt; dsimp only; omega)]
      exact hB_last i
  set j₁ : Fin (m + 3) := j₀.succAbove ⟨0, by omega⟩
  have hne01 : j₀ ≠ j₁ := (j₀.succAbove_ne ⟨0, by omega⟩).symm
  obtain ⟨e, he0, he1⟩ := exists_colPerm_appendPair j₀ j₁ hne01
  have hB_min := minimizer_of_permanent_eq (hB_perm.trans hperm)
  have haf_eq := (minimizer_avgCols_and_af_eq hB_ds hB_min hne01).2 e he0 he1
  have hc_pos : ∀ (r : Fin (m + 1)) (i : Fin (m + 3)), 0 < B i (e ⟨r.val, by omega⟩) := by
    intro r i
    refine hB_pos_other i _ fun h => ?_
    have hval := congrArg Fin.val (e.injective (h.trans he0.symm))
    have hr_lt := r.isLt
    dsimp only at hval
    omega
  obtain ⟨t, ht⟩ := (permanent_alexandrov_fenchel_eq_iff hc_pos (fun i => B i j₀)
    (fun i => hB_pos_other i j₁ hne01.symm)).mp haf_eq
  have hcol_eq : ∀ i, B i j₀ = B i j₁ := by
    have hsum : ∑ i : Fin (m + 3), B i j₀ = ∑ i : Fin (m + 3), t * B i j₁ :=
      Finset.sum_congr rfl fun i _ => congrFun ht i
    rw [← Finset.mul_sum, sum_col_of_mem_doublyStochastic hB_ds j₀,
      sum_col_of_mem_doublyStochastic hB_ds j₁, mul_one] at hsum
    intro i; simpa only [← hsum, one_smul] using congrFun ht i
  rw [← hB_j0 i₀, hcol_eq i₀]
  exact hB_pos_other i₀ j₁ hne01.symm

/-- **Egorychev's (1981) exact van der Waerden uniqueness theorem (`Fin n`)**
[Egorychev1981], sharpening the Egorychev–Falikman lower bound [Falikman1981]: a doubly stochastic
`n × n` matrix `A` achieves `A.permanent = n! / n ^ n` if and only if `A = J_n / n`. -/
theorem permanent_eq_factorial_div_pow_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    A.permanent = (n.factorial : ℝ) / (n : ℝ) ^ n ↔
      A = Matrix.of fun _ _ : Fin n => (1 : ℝ) / (n : ℝ) := by
  refine ⟨?_, fun h => by rw [h, Matrix.permanent_uniformDoublyStochastic]⟩
  intro hperm
  match n with
  | 0 => ext i; exact Fin.elim0 i
  | 1 =>
    ext i j; fin_cases i; fin_cases j
    have hrow := sum_row_of_mem_doublyStochastic hA 0
    simp only [Fin.sum_univ_one] at hrow
    simp only [Matrix.of_apply, Nat.cast_one, div_one]; exact hrow
  | 2 => exact permanent_eq_factorial_div_pow_two hA hperm
  | m + 3 =>
    have hA_min := minimizer_of_permanent_eq hperm
    have hpos_all := minimizer_entry_pos_of_three_le hA hperm
    have hall_cols_eq : ∀ j₁ j₂ : Fin (m + 3), ∀ i : Fin (m + 3), A i j₁ = A i j₂ := by
      intro j₁ j₂
      by_cases hne : j₁ = j₂
      · subst hne; intro _; rfl
      · obtain ⟨e, he1, he2⟩ := exists_colPerm_appendPair j₁ j₂ hne
        have haf_eq := (minimizer_avgCols_and_af_eq hA hA_min hne).2 e he1 he2
        obtain ⟨t, ht⟩ := (permanent_alexandrov_fenchel_eq_iff
          (fun r i => hpos_all i _) (fun i => A i j₁) (fun i => hpos_all i j₂)).mp haf_eq
        have ht1 : t = 1 := by
          have h1 := congrArg (fun f : Fin (m + 3) → ℝ => ∑ i, f i) ht
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
            sum_col_of_mem_doublyStochastic hA j₁, sum_col_of_mem_doublyStochastic hA j₂,
            mul_one] at h1
          exact h1.symm
        intro i; simpa only [ht1, one_smul] using congrFun ht i
    ext i j
    have hrow := sum_row_of_mem_doublyStochastic hA i
    have hconst : ∑ k : Fin (m + 3), A i k = ((m + 3 : ℕ) : ℝ) * A i j := by
      calc ∑ k : Fin (m + 3), A i k
          = ∑ _k : Fin (m + 3), A i j := Finset.sum_congr rfl fun k _ => hall_cols_eq k j i
        _ = ((m + 3 : ℕ) : ℝ) * A i j := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst] at hrow
    simp only [Matrix.of_apply]
    exact eq_div_of_mul_eq (by positivity) (by linarith)

/-- **Egorychev's (1981) exact van der Waerden uniqueness theorem (`Fintype ι`)**
[Egorychev1981], sharpening the Egorychev–Falikman lower bound [Falikman1981]: over any finite index
type `ι`, a doubly stochastic matrix `A` attains `|ι|! / |ι| ^ |ι|` if and only if
`A = J / |ι|`. -/
theorem permanent_eq_factorial_div_pow_of_fintype_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ doublyStochastic ℝ ι) :
    A.permanent = ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι ↔
      A = Matrix.of fun _ _ : ι => (1 : ℝ) / (Fintype.card ι : ℝ) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hAe : A.reindex e e ∈ doublyStochastic ℝ (Fin (Fintype.card ι)) :=
    reindex_mem_doublyStochastic hA
  have hperm_re : (A.reindex e e).permanent = A.permanent :=
    Matrix.permanent_submatrix_equiv e.symm A
  rw [← hperm_re, permanent_eq_factorial_div_pow_iff hAe]
  constructor
  · intro h
    ext i j
    have := congrArg (fun M : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ =>
      M (e i) (e j)) h
    simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.of_apply] using this
  · intro h
    rw [h]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]

end Matrix
