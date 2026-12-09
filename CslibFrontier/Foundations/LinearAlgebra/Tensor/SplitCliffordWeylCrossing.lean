/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.GroupWithZero.Invertible
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Division-Free Split-Clifford Weyl Spinor Crossing Systems and Clifford Split Classification

Constructs division-free, `{-1, 0, 1}`-valued split-Clifford Weyl spinor matrices over `ℤ` for all
dimensions `(2 ^ m, 2 * m + 2)` and classifies nondegenerate bilinear Clifford splits over
algebraically closed fields:

1. **Division-free integer Weyl spinor pairs (`weylPairSwap`, `weylSpinorPair`,
   `weylSpinorPair_anticomm`, `exists_weyl_twoCutCrossing_coords`):**
   Inductively constructs `(Σ^(m), Σ̃^(m)) : Fin (2 * m + 2) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ`
   from `{-1, 0, 1}` blocks satisfying exact anticommutation
   `Σ_a * Σ̃_b + Σ_b * Σ̃_a = δ_{a, weylPairSwap m b} • 1` (with zero factor of `2⁻¹`). Mapping
   along `Int.castRingHom R` yields a rank-`2 ^ m` two-cut crossing decomposition of
   `(2 ^ m, 2 * m + 2)` over every commutative ring `R` (including `ℤ`, `ZMod 2`, and `ZMod 4`),
   giving `8 × 8` rank `≤ 8` at `m = 3`.
2. **Exact Clifford split classification (`exists_cliffordSplit_iff_two_pow_dvd`,
   `exists_square_cliffordSplit_iff_mem`, `exists_cliffordSplit_charTwo_even_iff_two_pow_dvd`):**
   Over any algebraically closed field `L` with `(2 : L) ≠ 0`, linear maps
   `S, St : (Fin dY → L) →ₗ[L] Matrix (Fin dX) (Fin dX) L` satisfying
   `S y * St y' + S y' * St y = (y ⬝ᵥ B *ᵥ y') • 1` for a symmetric invertible matrix `B` exist
   (`1 ≤ dY`, for every `dX : ℕ` including `dX = 0`) if and only if
   `(Even dY ∧ 2 ^ (dY / 2 - 1) ∣ dX) ∨ (Odd dY ∧ 2 ^ (dY / 2) ∣ dX)`—hence on square dimensions
   `dX = dY = d ≥ 1` if and only if `d ∈ {1, 2, 4, 8}`—together with the characteristic-`2`
   hyperbolic counterpart with isotropic diagonal condition `S (e_a) * St (e_a) = 0`.

## Layer note

This module depends only on Mathlib and `CslibFrontier.Init` so that downstream modules in
`CslibFrontier/Foundations/LinearAlgebra/Tensor/HurwitzRadonCrossingRank.lean`
(`Cslib.Tensor.IsAsymTwoCutSplit`) and other crossing-rank consumers can use
`exists_weyl_twoCutCrossing_coords` without layer inversion.

## Main definitions

* `Cslib.Tensor.weylPairSwap`: pair-swap involution `2r ↔ 2r + 1` on `Fin (2 * m + 2)`.
* `Cslib.Tensor.weylSpinorPair`: recursive division-free Weyl spinor matrix pair over `ℤ`.

## Main results

* `Cslib.Tensor.weylPairSwap_involutive`
* `Cslib.Tensor.weylSpinorPair_anticomm`
* `Cslib.Tensor.exists_weyl_twoCutCrossing_coords`
* `Cslib.Tensor.exists_cliffordSplit_iff_two_pow_dvd`
* `Cslib.Tensor.exists_square_cliffordSplit_iff_mem`
* `Cslib.Tensor.exists_cliffordSplit_charTwo_even_iff_two_pow_dvd`
-/

public section

namespace Cslib.Tensor

open _root_.Matrix Finset
open scoped BigOperators

/-! ### Section 1: Pair-Swap Involution and Unimodular Integer Weyl Spinor Matrices -/

/-- Pair-swap involution `2r ↔ 2r + 1` on `Fin (2 * m + 2)`. -/
@[expose] def weylPairSwap (m : ℕ) (a : Fin (2 * m + 2)) : Fin (2 * m + 2) :=
  ⟨if Even a.val then a.val + 1 else a.val - 1, by
    rcases Nat.even_or_odd' a.val with ⟨k, hk | hk⟩ <;> simp [hk] <;> omega⟩

/-- `weylPairSwap m` is an involution on `Fin (2 * m + 2)`. -/
@[simp] theorem weylPairSwap_involutive (m : ℕ) (a : Fin (2 * m + 2)) :
    weylPairSwap m (weylPairSwap m a) = a := by
  ext
  simp only [weylPairSwap, Nat.even_iff]
  split_ifs <;> omega

private theorem weylPairSwap_ne_self (m : ℕ) (a : Fin (2 * m + 2)) :
    weylPairSwap m a ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  simp only [weylPairSwap, Nat.even_iff] at hv
  split_ifs at hv <;> omega

private theorem weylPairSwap_succ_lt {m : ℕ} {a : Fin (2 * (m + 1) + 2)}
    (ha : a.val < 2 * m + 2) :
    (weylPairSwap (m + 1) a).val = (weylPairSwap m ⟨a.val, ha⟩).val := rfl

/-- Recursive division-free split-Clifford Weyl spinor matrices `(Σ^(m), Σ̃^(m))`
of size `2 ^ m × 2 ^ m` indexed by `Fin (2 * m + 2)` (with zero factor of `2⁻¹`). -/
@[expose] def weylSpinorPair : (m : ℕ) →
    (Fin (2 * m + 2) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ) ×
    (Fin (2 * m + 2) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ)
  | 0 =>
    (fun a => if a.val = 0 then 1 else 0,
     fun a => if a.val = 0 then 0 else 1)
  | m + 1 =>
    let (S, St) := weylSpinorPair m
    let d := 2 ^ m
    have hd : 2 ^ (m + 1) = d + d := by rw [Nat.pow_succ, Nat.mul_two]
    let liftDiag (A B : Matrix (Fin d) (Fin d) ℤ) :
        Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℤ :=
      of fun i j =>
        if hi : i.val < d then
          if hj : j.val < d then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else
          if hj : j.val < d then 0 else B ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩
    let E12 : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℤ :=
      of fun i j => if i.val < d ∧ j.val = i.val + d then 1 else 0
    let E21 : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℤ :=
      of fun i j => if d ≤ i.val ∧ i.val = j.val + d then 1 else 0
    (fun a => if ha : a.val < 2 * m + 2 then liftDiag (S ⟨a.val, ha⟩) (-St ⟨a.val, ha⟩)
              else if a.val = 2 * m + 2 then E12 else E21,
     fun a => if ha : a.val < 2 * m + 2 then liftDiag (St ⟨a.val, ha⟩) (-S ⟨a.val, ha⟩)
              else if a.val = 2 * m + 2 then E12 else E21)

private def weylLiftDiag {m : ℕ} (A B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ) :
    Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℤ :=
  let d := 2 ^ m
  have _hd : 2 ^ (m + 1) = d + d := by rw [Nat.pow_succ, Nat.mul_two]
  of fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < d then 0 else B ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩

private def weylE12 (m : ℕ) : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℤ :=
  of fun i j => if i.val < 2 ^ m ∧ j.val = i.val + 2 ^ m then 1 else 0

private def weylE21 (m : ℕ) : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℤ :=
  of fun i j => if 2 ^ m ≤ i.val ∧ i.val = j.val + 2 ^ m then 1 else 0

private theorem sum_fin_two_pow_succ {M : Type*} [AddCommMonoid M] (m : ℕ)
    (f : Fin (2 ^ (m + 1)) → M) :
    (∑ k : Fin (2 ^ (m + 1)), f k) =
      (∑ k : Fin (2 ^ m), f ⟨k.val, by have := k.isLt; rw [Nat.pow_succ]; omega⟩) +
      (∑ k : Fin (2 ^ m), f ⟨k.val + 2 ^ m, by have := k.isLt; rw [Nat.pow_succ]; omega⟩) := by
  let d := 2 ^ m
  have hd : 2 ^ (m + 1) = d + d := by rw [Nat.pow_succ, Nat.mul_two]
  let embL : Fin d ↪ Fin (2 ^ (m + 1)) :=
    ⟨fun k => ⟨k.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let embR : Fin d ↪ Fin (2 ^ (m + 1)) :=
    ⟨fun k => ⟨k.val + d, by omega⟩, fun a b h => Fin.ext (by
      have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  have hdisj : Disjoint (univ.map embL) (univ.map embR) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    obtain ⟨a, _, rfl⟩ := mem_map.mp hxL
    obtain ⟨b, _, hb⟩ := mem_map.mp hxR
    have hv : a.val = b.val + d := congrArg Fin.val hb.symm
    omega
  have huniv : (univ : Finset (Fin (2 ^ (m + 1)))) = univ.map embL ∪ univ.map embR := by
    ext x
    simp only [mem_univ, mem_union, mem_map, true_and, true_iff]
    by_cases hx : x.val < d
    · exact Or.inl ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨x.val - d, by omega⟩, Fin.ext (by
        change x.val - d + d = x.val; omega)⟩
  conv_lhs => rw [huniv]
  rw [sum_union hdisj, sum_map, sum_map]
  rfl

private theorem weylLiftDiag_mul {m : ℕ} (A₁ B₁ A₂ B₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ) :
    weylLiftDiag A₁ B₁ * weylLiftDiag A₂ B₂ = weylLiftDiag (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_two_pow_succ]
  dsimp only [weylLiftDiag, of_apply]
  by_cases hi : i.val < 2 ^ m <;> by_cases hj : j.val < 2 ^ m
  · simp only [hi, hj, ↓reduceDIte]
    have h2 : ∀ k : Fin (2 ^ m), ¬ (k.val + 2 ^ m < 2 ^ m) := fun k => by omega
    simp [h2, Matrix.mul_apply]
  · simp only [hi, hj, ↓reduceDIte]
    have h2 : ∀ k : Fin (2 ^ m), ¬ (k.val + 2 ^ m < 2 ^ m) := fun k => by omega
    simp [h2]
  · simp only [hi, hj, ↓reduceDIte]
    have h2 : ∀ k : Fin (2 ^ m), ¬ (k.val + 2 ^ m < 2 ^ m) := fun k => by omega
    simp [h2]
  · simp only [hi, hj, ↓reduceDIte]
    have h2 : ∀ k : Fin (2 ^ m), ¬ (k.val + 2 ^ m < 2 ^ m) := fun k => by omega
    simp [h2, Matrix.mul_apply]

private theorem weylLiftDiag_add {m : ℕ} (A₁ B₁ A₂ B₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ) :
    weylLiftDiag A₁ B₁ + weylLiftDiag A₂ B₂ = weylLiftDiag (A₁ + A₂) (B₁ + B₂) := by
  ext i j
  dsimp only [Matrix.add_apply, weylLiftDiag, of_apply]
  by_cases hi : i.val < 2 ^ m <;> by_cases hj : j.val < 2 ^ m <;> simp [hi, hj]

private theorem weylLiftDiag_zero (m : ℕ) :
    weylLiftDiag (0 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ) 0 = 0 := by
  ext i j
  dsimp only [weylLiftDiag, of_apply, Matrix.zero_apply]
  by_cases hi : i.val < 2 ^ m <;> by_cases hj : j.val < 2 ^ m <;> simp [hi, hj]

private theorem weylLiftDiag_one (m : ℕ) :
    weylLiftDiag (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ) 1 = 1 := by
  ext i j
  dsimp only [weylLiftDiag, of_apply]
  by_cases hi : i.val < 2 ^ m <;> by_cases hj : j.val < 2 ^ m
  · simp [hi, hj, Matrix.one_apply, Fin.ext_iff]
  · have hne : i ≠ j := fun h => hj (h ▸ hi)
    simp [hi, hj, hne]
  · have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    simp [hi, hj, hne]
  · have heq : (i.val - 2 ^ m = j.val - 2 ^ m) ↔ i = j := by
      rw [Fin.ext_iff]; omega
    simp [hi, hj, Matrix.one_apply, Fin.ext_iff, heq]

private theorem weylLiftDiag_anticomm_E12 {m : ℕ} (A B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ) :
    weylLiftDiag A (-B) * weylE12 m + weylE12 m * weylLiftDiag B (-A) = 0 := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, sum_fin_two_pow_succ,
    sum_fin_two_pow_succ, Matrix.zero_apply]
  dsimp only [weylLiftDiag, weylE12, of_apply, Matrix.neg_apply]
  have hnot : ∀ k : Fin (2 ^ m), ¬ (k.val + 2 ^ m < 2 ^ m) := fun k => by omega
  by_cases hi : i.val < 2 ^ m <;> by_cases hj : j.val < 2 ^ m
  · have hj_ne : ∀ k : Fin (2 ^ m), j.val ≠ k.val + 2 ^ m := fun k => by omega
    have hi_ne : ∀ k : Fin (2 ^ m), k.val ≠ i.val + 2 ^ m := fun k => by omega
    simp [hi, hj, hnot, hj_ne, hi_ne]
  · have hd : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
    let j0 : Fin (2 ^ m) := ⟨j.val - 2 ^ m, by omega⟩
    let i0 : Fin (2 ^ m) := ⟨i.val, hi⟩
    have hlhs : (∑ k : Fin (2 ^ m),
        A i0 k * (if k.val < 2 ^ m ∧ j.val = k.val + 2 ^ m then (1 : ℤ) else 0)) = A i0 j0 := by
      rw [sum_eq_single j0]
      · have hcond : j0.val < 2 ^ m ∧ j.val = j0.val + 2 ^ m := ⟨j0.isLt, by dsimp [j0]; omega⟩
        rw [ite_eq_left hcond, mul_one]
      · intro k _ hk
        have hnc : ¬ (k.val < 2 ^ m ∧ j.val = k.val + 2 ^ m) := by
          rintro ⟨_, hjk⟩; exact hk (Fin.ext (by dsimp [j0]; omega))
        rw [ite_eq_right hnc, mul_zero]
      · simp
    have hrhs : (∑ k : Fin (2 ^ m),
        (if k.val + 2 ^ m = i.val + 2 ^ m then (1 : ℤ) else 0) * (-A k j0)) =
        -A i0 j0 := by
      rw [sum_eq_single i0]
      · rw [ite_eq_left rfl, one_mul]
      · intro k _ hk
        have hnc : ¬ (k.val + 2 ^ m = i.val + 2 ^ m) := fun hik =>
          hk (Fin.ext (by dsimp [i0]; omega))
        rw [ite_eq_right hnc, zero_mul]
      · simp
    have hne_i : ∀ k : Fin (2 ^ m), k.val ≠ i.val + 2 ^ m := fun k => by omega
    have hsub : ∀ k : Fin (2 ^ m),
        (⟨k.val + 2 ^ m - 2 ^ m, by omega⟩ : Fin (2 ^ m)) = k := fun k => Fin.ext (by simp)
    have hlhs' : (∑ k : Fin (2 ^ m),
        (if hk : k.val < 2 ^ m then A i0 ⟨k.val, hk⟩ else 0) *
          (if k.val < 2 ^ m ∧ j.val = k.val + 2 ^ m then (1 : ℤ) else 0)) = A i0 j0 := by
      refine (sum_congr rfl fun k _ => ?_).trans hlhs
      rw [dite_eq_left k.isLt]
    simp only [hi, hj, ↓reduceDIte, hnot, hne_i, hsub, true_and, false_and, and_false, ↓reduceIte,
      mul_zero, zero_mul, sum_const_zero, add_zero, zero_add]
    exact hlhs'.symm ▸ hrhs.symm ▸ add_neg_cancel (A i0 j0)
  · simp [hi, hj, hnot]
  · simp [hi, hj, hnot]

private theorem weylLiftDiag_anticomm_E21 {m : ℕ} (A B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ) :
    weylLiftDiag A (-B) * weylE21 m + weylE21 m * weylLiftDiag B (-A) = 0 := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, sum_fin_two_pow_succ,
    sum_fin_two_pow_succ, Matrix.zero_apply]
  dsimp only [weylLiftDiag, weylE21, of_apply, Matrix.neg_apply]
  have hnot : ∀ k : Fin (2 ^ m), ¬ (k.val + 2 ^ m < 2 ^ m) := fun k => by omega
  have hge : ∀ k : Fin (2 ^ m), 2 ^ m ≤ k.val + 2 ^ m := fun k => by omega
  have hnle : ∀ k : Fin (2 ^ m), ¬ (2 ^ m ≤ k.val) := fun k => by omega
  by_cases hi : i.val < 2 ^ m <;> by_cases hj : j.val < 2 ^ m
  · have hi_nle : ¬ (2 ^ m ≤ i.val) := by omega
    simp [hi, hj, hnot, hnle, hi_nle]
  · have hi_nle : ¬ (2 ^ m ≤ i.val) := by omega
    simp [hi, hj, hnot, hnle, hi_nle, hge]
  · have hd : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
    have hi_ge : 2 ^ m ≤ i.val := by omega
    let i0 : Fin (2 ^ m) := ⟨i.val - 2 ^ m, by omega⟩
    let j0 : Fin (2 ^ m) := ⟨j.val, hj⟩
    have hlhs : (∑ k : Fin (2 ^ m),
        (-B i0 k) * (if 2 ^ m ≤ k.val + 2 ^ m ∧
            k.val + 2 ^ m = j.val + 2 ^ m then (1 : ℤ) else 0)) =
        -B i0 j0 := by
      rw [sum_eq_single j0]
      · have hcond : 2 ^ m ≤ j0.val + 2 ^ m ∧ j0.val + 2 ^ m = j.val + 2 ^ m := ⟨by omega, rfl⟩
        rw [ite_eq_left hcond, mul_one]
      · intro k _ hk
        have hnc : ¬ (2 ^ m ≤ k.val + 2 ^ m ∧ k.val + 2 ^ m = j.val + 2 ^ m) := by
          rintro ⟨_, hkj⟩; exact hk (Fin.ext (by dsimp [j0]; omega))
        rw [ite_eq_right hnc, mul_zero]
      · simp
    have hrhs : (∑ k : Fin (2 ^ m),
        (if 2 ^ m ≤ i.val ∧ i.val = k.val + 2 ^ m then (1 : ℤ) else 0) * B k j0) = B i0 j0 := by
      rw [sum_eq_single i0]
      · have hcond : 2 ^ m ≤ i.val ∧ i.val = i0.val + 2 ^ m := ⟨hi_ge, by dsimp [i0]; omega⟩
        rw [ite_eq_left hcond, one_mul]
      · intro k _ hk
        have hnc : ¬ (2 ^ m ≤ i.val ∧ i.val = k.val + 2 ^ m) := by
          rintro ⟨_, hik⟩; exact hk (Fin.ext (by dsimp [i0]; omega))
        rw [ite_eq_right hnc, zero_mul]
      · simp
    have hsub : ∀ k : Fin (2 ^ m),
        (⟨k.val + 2 ^ m - 2 ^ m, by omega⟩ : Fin (2 ^ m)) = k := fun k => Fin.ext (by simp)
    have hlt_k : ∀ k : Fin (2 ^ m), k.val < 2 ^ m := fun k => k.isLt
    have hne_r : ∀ k : Fin (2 ^ m), i.val ≠ k.val + 2 ^ m + 2 ^ m := fun k => by omega
    simp only [hi, hj, hlt_k, ↓reduceDIte, hnot, hnle, hne_r, false_and, and_false, ↓reduceIte,
      mul_zero, sum_const_zero, add_zero, zero_add, hsub]
    exact hlhs.symm ▸ hrhs.symm ▸ neg_add_cancel (B i0 j0)
  · have hd : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
    have hne_r : ∀ k : Fin (2 ^ m), i.val ≠ k.val + 2 ^ m + 2 ^ m := fun k => by omega
    have hj_ne' : ∀ k : Fin (2 ^ m), k.val ≠ j.val := fun k => by omega
    simp [hi, hj, hnot, hnle, hne_r, hj_ne']

private theorem weylE12_sq (m : ℕ) : weylE12 m * weylE12 m = 0 := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_two_pow_succ, Matrix.zero_apply]
  dsimp only [weylE12, of_apply]
  have h1 : ∀ k : Fin (2 ^ m), k.val ≠ i.val + 2 ^ m := fun k => by omega
  have h2 : ∀ k : Fin (2 ^ m), ¬ (k.val + 2 ^ m < 2 ^ m) := fun k => by omega
  simp [h1, h2]

private theorem weylE21_sq (m : ℕ) : weylE21 m * weylE21 m = 0 := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_two_pow_succ, Matrix.zero_apply]
  dsimp only [weylE21, of_apply]
  have h1 : ∀ k : Fin (2 ^ m), ¬ (2 ^ m ≤ k.val) := fun k => by omega
  have hd : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
  have h2 : ∀ k : Fin (2 ^ m), i.val ≠ k.val + 2 ^ m + 2 ^ m := fun k => by omega
  simp [h1, h2]

private theorem weylE12_E21_anticomm (m : ℕ) :
    weylE12 m * weylE21 m + weylE21 m * weylE12 m = 1 := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, sum_fin_two_pow_succ,
    sum_fin_two_pow_succ, Matrix.one_apply]
  dsimp only [weylE12, weylE21, of_apply]
  have hnle : ∀ k : Fin (2 ^ m), ¬ (2 ^ m ≤ k.val) := fun k => by omega
  have hnot : ∀ k : Fin (2 ^ m), ¬ (k.val + 2 ^ m < 2 ^ m) := fun k => by omega
  have hd : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
  by_cases hi : i.val < 2 ^ m
  · have hi_nle : ¬ (2 ^ m ≤ i.val) := by omega
    let i0 : Fin (2 ^ m) := ⟨i.val, hi⟩
    simp only [hnle, hnot, hi_nle, false_and, ↓reduceIte, mul_zero, zero_mul,
      sum_const_zero, zero_add, add_zero]
    rw [sum_eq_single i0]
    · have hc1 : i.val < 2 ^ m ∧ i0.val + 2 ^ m = i.val + 2 ^ m := ⟨hi, rfl⟩
      rw [ite_eq_left hc1, one_mul]
      by_cases hij : i = j
      · subst hij
        have hc2 : 2 ^ m ≤ i.val + 2 ^ m ∧ i.val + 2 ^ m = i.val + 2 ^ m := ⟨by omega, rfl⟩
        rw [ite_eq_left hc2, ite_eq_left rfl]
      · have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
        dsimp only [i0]
        simp [hij, hij']
    · intro k _ hk
      have hnc : ¬ (i.val < 2 ^ m ∧ k.val + 2 ^ m = i.val + 2 ^ m) := by
        rintro ⟨_, hik⟩; exact hk (Fin.ext (by dsimp [i0]; omega))
      rw [ite_eq_right hnc, zero_mul]
    · simp
  · have hi_ge : 2 ^ m ≤ i.val := by omega
    let i0 : Fin (2 ^ m) := ⟨i.val - 2 ^ m, by omega⟩
    have hne_r : ∀ k : Fin (2 ^ m), i.val ≠ k.val + 2 ^ m + 2 ^ m := fun k => by omega
    simp only [hi, hnot, hne_r, false_and, and_false, ↓reduceIte, zero_mul,
      sum_const_zero, zero_add, add_zero]
    rw [sum_eq_single i0]
    · have hc1 : 2 ^ m ≤ i.val ∧ i.val = i0.val + 2 ^ m := ⟨hi_ge, by dsimp [i0]; omega⟩
      rw [ite_eq_left hc1, one_mul]
      by_cases hij : i = j
      · subst hij
        have hc2 : i0.val < 2 ^ m ∧ i.val = i0.val + 2 ^ m := ⟨i0.isLt, by dsimp [i0]; omega⟩
        rw [ite_eq_left hc2, ite_eq_left rfl]
      · have hne : j.val ≠ i0.val + 2 ^ m := fun h => hij (Fin.ext (by dsimp [i0] at h; omega))
        simp [hij, hne]
    · intro k _ hk
      have hnc : ¬ (2 ^ m ≤ i.val ∧ i.val = k.val + 2 ^ m) := by
        rintro ⟨_, hik⟩; exact hk (Fin.ext (by dsimp [i0]; omega))
      rw [ite_eq_right hnc, zero_mul]
    · simp

/-- Exact division-free anticommutation over `ℤ`:
`Σ_a * Σ̃_b + Σ_b * Σ̃_a = δ_{a, weylPairSwap m b} • 1` (and symmetrically `Σ̃ * Σ`). -/
theorem weylSpinorPair_anticomm (m : ℕ) (a b : Fin (2 * m + 2)) :
    let (S, St) := weylSpinorPair m
    S a * St b + S b * St a = (if a = weylPairSwap m b then 1 else 0) ∧
    St a * S b + St b * S a = (if a = weylPairSwap m b then 1 else 0) := by
  induction m with
  | zero =>
    dsimp only [weylSpinorPair]
    fin_cases a <;> fin_cases b <;> decide
  | succ m ih =>
    have hstep :
        weylSpinorPair (m + 1) =
          (fun x => if hx : x.val < 2 * m + 2 then
              weylLiftDiag ((weylSpinorPair m).1 ⟨x.val, hx⟩) (-((weylSpinorPair m).2 ⟨x.val, hx⟩))
            else if x.val = 2 * m + 2 then weylE12 m else weylE21 m,
           fun x => if hx : x.val < 2 * m + 2 then
              weylLiftDiag ((weylSpinorPair m).2 ⟨x.val, hx⟩) (-((weylSpinorPair m).1 ⟨x.val, hx⟩))
            else if x.val = 2 * m + 2 then weylE12 m else weylE21 m) := rfl
    rw [hstep]
    dsimp only
    by_cases ha : a.val < 2 * m + 2 <;> by_cases hb : b.val < 2 * m + 2
    · simp only [ha, hb, ↓reduceDIte]
      let a' : Fin (2 * m + 2) := ⟨a.val, ha⟩
      let b' : Fin (2 * m + 2) := ⟨b.val, hb⟩
      obtain ⟨h1, h2⟩ := ih a' b'
      have hiff : (a = weylPairSwap (m + 1) b) ↔ (a' = weylPairSwap m b') := by
        rw [Fin.ext_iff, Fin.ext_iff, weylPairSwap_succ_lt hb]
      rw [weylLiftDiag_mul, weylLiftDiag_mul, weylLiftDiag_mul, weylLiftDiag_mul,
        neg_mul_neg, neg_mul_neg, neg_mul_neg, neg_mul_neg,
        weylLiftDiag_add, weylLiftDiag_add, h1, h2]
      by_cases heq : a' = weylPairSwap m b'
      · simp [hiff.mpr heq, heq, weylLiftDiag_one]
      · simp [mt hiff.mp heq, heq, weylLiftDiag_zero]
    · have hne_swap : a ≠ weylPairSwap (m + 1) b := by
        intro h
        have hv := congrArg Fin.val h
        simp only [weylPairSwap, Nat.even_iff] at hv
        have hb_hi : b.val < 2 * m + 4 := b.isLt
        split_ifs at hv <;> omega
      simp only [ha, hb, ↓reduceDIte, hne_swap, ↓reduceIte]
      by_cases hb2 : b.val = 2 * m + 2
      · simp only [hb2, ↓reduceIte]
        exact ⟨weylLiftDiag_anticomm_E12 _ _, weylLiftDiag_anticomm_E12 _ _⟩
      · simp only [hb2, ↓reduceIte]
        exact ⟨weylLiftDiag_anticomm_E21 _ _, weylLiftDiag_anticomm_E21 _ _⟩
    · have hne_swap : a ≠ weylPairSwap (m + 1) b := by
        intro h
        have hv := congrArg Fin.val h
        rw [weylPairSwap_succ_lt hb] at hv
        have := (weylPairSwap m ⟨b.val, hb⟩).isLt
        omega
      simp only [ha, hb, ↓reduceDIte, hne_swap, ↓reduceIte]
      by_cases ha2 : a.val = 2 * m + 2
      · simp only [ha2, ↓reduceIte]
        rw [add_comm (weylE12 m * _), add_comm (weylE12 m * _)]
        exact ⟨weylLiftDiag_anticomm_E12 _ _, weylLiftDiag_anticomm_E12 _ _⟩
      · simp only [ha2, ↓reduceIte]
        rw [add_comm (weylE21 m * _), add_comm (weylE21 m * _)]
        exact ⟨weylLiftDiag_anticomm_E21 _ _, weylLiftDiag_anticomm_E21 _ _⟩
    · simp only [ha, hb, ↓reduceDIte]
      have ha_hi : a.val < 2 * m + 4 := a.isLt
      have hb_hi : b.val < 2 * m + 4 := b.isLt
      by_cases ha2 : a.val = 2 * m + 2 <;> by_cases hb2 : b.val = 2 * m + 2
      · have hne : a ≠ weylPairSwap (m + 1) b := by
          intro h; have hv := congrArg Fin.val h
          simp only [weylPairSwap, Nat.even_iff] at hv
          split_ifs at hv <;> omega
        rw [ite_eq_right hne]
        simp [ha2, hb2, weylE12_sq]
      · have heq : a = weylPairSwap (m + 1) b := Fin.ext (by
          simp only [weylPairSwap, Nat.even_iff]
          split_ifs <;> omega)
        rw [ite_eq_left heq]
        simp only [ha2, hb2, ↓reduceIte]
        exact ⟨weylE12_E21_anticomm m, weylE12_E21_anticomm m⟩
      · have heq : a = weylPairSwap (m + 1) b := Fin.ext (by
          simp only [weylPairSwap, Nat.even_iff]
          split_ifs <;> omega)
        rw [ite_eq_left heq]
        simp only [ha2, hb2, ↓reduceIte]
        rw [add_comm (weylE21 m * weylE12 m), weylE12_E21_anticomm]
        exact ⟨rfl, rfl⟩
      · have hne : a ≠ weylPairSwap (m + 1) b := by
          intro h; have hv := congrArg Fin.val h
          simp only [weylPairSwap, Nat.even_iff] at hv
          split_ifs at hv <;> omega
        rw [ite_eq_right hne]
        simp [ha2, hb2, weylE21_sq]

private theorem weylSpinorPair_mul_self_zero (m : ℕ) (a : Fin (2 * m + 2)) :
    (weylSpinorPair m).1 a * (weylSpinorPair m).2 a = 0 ∧
    (weylSpinorPair m).2 a * (weylSpinorPair m).1 a = 0 := by
  have h := weylSpinorPair_anticomm m a a
  dsimp only at h
  rw [ite_eq_right (weylPairSwap_ne_self m a).symm] at h
  constructor <;> ext i j <;>
    [have hij := congrFun (congrFun h.1 i) j; have hij := congrFun (congrFun h.2 i) j] <;>
    simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢ <;> omega

/-- Over every commutative ring `R` (including `ℤ`, `ZMod 2`, and `ZMod 4`) and every `m : ℕ`,
the `(2 ^ m, 2 * m + 2)` crossing Kronecker identity admits an explicit rank-`2 ^ m` two-cut
coordinate split. -/
theorem exists_weyl_twoCutCrossing_coords (R : Type*) [CommRing R] (m : ℕ) :
    ∃ (u v p q : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 * m + 2) → R),
      ∀ (i i' : Fin (2 ^ m)) (a b : Fin (2 * m + 2)),
        (∑ α : Fin (2 ^ m), u α i a * v α i' b) + (∑ β : Fin (2 ^ m), p β i b * q β i' a) =
          if i = i' ∧ a = b then 1 else 0 := by
  let S := (weylSpinorPair m).1
  let St := (weylSpinorPair m).2
  refine ⟨fun α i a => ((S a i α : ℤ) : R),
    fun α i' b => ((St (weylPairSwap m b) α i' : ℤ) : R),
    fun β i b => ((S (weylPairSwap m b) i β : ℤ) : R),
    fun β i' a => ((St a β i' : ℤ) : R),
    fun i i' a b => ?_⟩
  have hanti := (weylSpinorPair_anticomm m a (weylPairSwap m b)).1
  rw [weylPairSwap_involutive] at hanti
  have hentry := congrArg (fun M => ((M i i' : ℤ) : R)) hanti
  simp only [Matrix.add_apply, Matrix.mul_apply, Int.cast_add, Int.cast_sum, Int.cast_mul] at hentry
  rw [hentry]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Matrix.one_apply]
    by_cases hii : i = i' <;> simp [hii]
  · simp [hab, Matrix.zero_apply]

/-! ### Section 2: Block-Diagonal Spinor Lifts and Subspace-Splitting Divisibility -/

private def blockRepeat {R : Type*} [Zero R] {n dX : ℕ} (q : ℕ) (_hq : dX = n * q)
    (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin dX) (Fin dX) R :=
  of fun i j =>
    if i.val / n = j.val / n then
      M ⟨i.val % n, Nat.mod_lt _ hn⟩ ⟨j.val % n, Nat.mod_lt _ hn⟩
    else 0

private theorem blockRepeat_add {R : Type*} [AddZeroClass R] {n dX : ℕ} (q : ℕ)
    (hq : dX = n * q) (hn : 1 ≤ n) (M₁ M₂ : Matrix (Fin n) (Fin n) R) :
    blockRepeat q hq hn (M₁ + M₂) = blockRepeat q hq hn M₁ + blockRepeat q hq hn M₂ := by
  ext i j
  dsimp only [blockRepeat, of_apply, Matrix.add_apply]
  split_ifs <;> simp

private theorem blockRepeat_zero {R : Type*} [Zero R] {n dX : ℕ} (q : ℕ)
    (hq : dX = n * q) (hn : 1 ≤ n) :
    blockRepeat q hq hn (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext i j
  dsimp only [blockRepeat, of_apply, Matrix.zero_apply]
  split_ifs <;> rfl

private theorem blockRepeat_one {R : Type*} [Zero R] [One R] {n dX : ℕ} (q : ℕ)
    (hq : dX = n * q) (hn : 1 ≤ n) :
    blockRepeat q hq hn (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  dsimp only [blockRepeat, of_apply]
  by_cases hdiv : i.val / n = j.val / n
  · simp only [hdiv, ↓reduceIte, Matrix.one_apply, Fin.ext_iff]
    by_cases hmod : i.val % n = j.val % n
    · have hij : i.val = j.val := by
        rw [← Nat.div_add_mod i.val n, ← Nat.div_add_mod j.val n, hdiv, hmod]
      simp [hij]
    · have hij : i.val ≠ j.val := fun h => hmod (by rw [h])
      simp [hmod, hij]
  · have hij : i ≠ j := fun h => hdiv (by rw [h])
    simp [hdiv, hij]

private theorem blockRepeat_mul {R : Type*} [Semiring R] {n dX : ℕ} (q : ℕ)
    (hq : dX = n * q) (hn : 1 ≤ n) (M₁ M₂ : Matrix (Fin n) (Fin n) R) :
    blockRepeat q hq hn M₁ * blockRepeat q hq hn M₂ = blockRepeat q hq hn (M₁ * M₂) := by
  subst hq
  ext i j
  rw [Matrix.mul_apply]
  dsimp only [blockRepeat, of_apply]
  by_cases hdiv : i.val / n = j.val / n
  · simp only [hdiv, ↓reduceIte, Matrix.mul_apply]
    have hq_lt : j.val / n < q := (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mul_comm n q ▸ j.isLt)
    let emb : Fin n → Fin (n * q) := fun r =>
      ⟨n * (j.val / n) + r.val, by
        have hr := r.isLt
        calc n * (j.val / n) + r.val < n * (j.val / n) + n := by omega
          _ = n * (j.val / n + 1) := by ring
          _ ≤ n * q := Nat.mul_le_mul_left n hq_lt⟩
    have hdiv_emb : ∀ r : Fin n, (emb r).val / n = j.val / n := fun r => by
      dsimp only [emb]
      rw [Nat.mul_add_div hn, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod_emb : ∀ r : Fin n, (emb r).val % n = r.val := fun r => by
      dsimp only [emb]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    rw [← sum_subset (s₁ := univ.image emb) (subset_univ _)]
    · rw [sum_image (fun a _ b _ hab => Fin.ext (by
        have h1 := hmod_emb a; have h2 := hmod_emb b; rw [hab] at h1; omega))]
      refine sum_congr rfl fun r _ => ?_
      simp [hdiv_emb r, hmod_emb r]
    · intro k _ hk_not
      have hkne : k.val / n ≠ j.val / n := by
        intro hkj
        apply hk_not
        rw [mem_image]
        refine ⟨⟨k.val % n, Nat.mod_lt _ hn⟩, mem_univ _, Fin.ext ?_⟩
        dsimp only [emb]
        rw [← hkj]
        exact Nat.div_add_mod k.val n
      simp [hkne, hkne.symm]
  · simp only [hdiv, ↓reduceIte]
    refine sum_eq_zero fun k _ => ?_
    by_cases hik : i.val / n = k.val / n
    · have hkj : k.val / n ≠ j.val / n := fun h => hdiv (hik.trans h)
      simp [hik, hkj]
    · simp [hik]

/-- Subspace-splitting induction for pairwise anticommuting linear involutions (`E_j ^ 2 = id`,
`E_j ∘ E_l = - E_l ∘ E_j` for `j ≠ l`) over an algebraically closed field of characteristic `≠ 2`:
`2 * m` pairwise anticommuting involutions on `V` force `2 ^ m ∣ finrank L V`. -/
private theorem two_pow_dvd_finrank_of_anticomm_involutions {L : Type*} [Field L] [IsAlgClosed L]
    (h2 : (2 : L) ≠ 0) :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
      (E : Fin (2 * m) → V →ₗ[L] V),
      (∀ j, E j ∘ₗ E j = LinearMap.id) →
      (∀ j l, j ≠ l → E j ∘ₗ E l + E l ∘ₗ E j = 0) →
      2 ^ m ∣ Module.finrank L V
  | 0, _, _, _, _, _, _, _ => one_dvd _
  | m + 1, V, _, _, _, E, hsq, hanti => by
    obtain ⟨ι, hι_sq⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) (by decide : 0 < 2)
    have hι2 : ι * ι = -1 := by simpa [sq] using hι_sq
    let i0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    let i1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
    have h01_ne : i0 ≠ i1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    let P : V →ₗ[L] V := (2⁻¹ : L) • (LinearMap.id + E i0)
    let Q : V →ₗ[L] V := (2⁻¹ : L) • (LinearMap.id - E i0)
    have hE0_apply : ∀ v : V, E i0 (E i0 v) = v :=
      fun v => LinearMap.congr_fun (hsq i0) v
    have hPQ_sum : ∀ v : V, P v + Q v = v := fun v => by
      simp only [P, Q, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.id_apply]
      rw [← smul_add, add_add_sub_cancel, ← two_smul L v, smul_smul, inv_mul_cancel₀ h2, one_smul]
    have hPQ_zero : ∀ v : V, P (Q v) = 0 := fun v => by
      simp only [P, Q, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.id_apply, map_smul, map_sub, hE0_apply]
      rw [add_comm (E i0 v) v, sub_self, smul_zero]
    have hPP : ∀ v : V, P (P v) = P v := fun v => by
      have := congrArg P (hPQ_sum v)
      rwa [map_add, hPQ_zero, add_zero] at this
    have hkerP : LinearMap.ker P = LinearMap.range Q := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      refine ⟨fun hv => ⟨v, ?_⟩, fun ⟨w, hw⟩ => hw ▸ hPQ_zero w⟩
      have := hPQ_sum v
      rw [hv, zero_add] at this
      exact this
    have hE01_anti : ∀ v : V, E i0 (E i1 v) = - E i1 (E i0 v) := fun v => by
      have := LinearMap.congr_fun (hanti i0 i1 h01_ne) v
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at this
      exact eq_neg_of_add_eq_zero_left this
    have hE1_P : ∀ v : V, E i1 (P v) = Q (E i1 v) := fun v => by
      simp only [P, Q, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.id_apply, map_smul, map_add]
      congr 1
      have h10 := LinearMap.congr_fun (hanti i1 i0 h01_ne.symm) v
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h10
      rw [eq_neg_of_add_eq_zero_right h10, sub_neg_eq_add]
    have hE1_Q : ∀ v : V, E i1 (Q v) = P (E i1 v) := fun v => by
      simp only [P, Q, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.id_apply, map_smul, map_sub]
      congr 1
      have h10 := LinearMap.congr_fun (hanti i1 i0 h01_ne.symm) v
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h10
      rw [eq_neg_of_add_eq_zero_right h10, sub_eq_add_neg]
    have hE1_apply : ∀ v : V, E i1 (E i1 v) = v :=
      fun v => LinearMap.congr_fun (hsq i1) v
    let eqvPQ : LinearMap.range P ≃ₗ[L] LinearMap.range Q :=
      { toFun := fun x => ⟨E i1 x.val, by
          obtain ⟨v, hv⟩ := x.property
          exact ⟨E i1 v, (hE1_P v).symm.trans (congrArg (E i1) hv)⟩⟩
        invFun := fun y => ⟨E i1 y.val, by
          obtain ⟨v, hv⟩ := y.property
          exact ⟨E i1 v, (hE1_Q v).symm.trans (congrArg (E i1) hv)⟩⟩
        left_inv := fun x => Subtype.ext (hE1_apply x.val)
        right_inv := fun y => Subtype.ext (hE1_apply y.val)
        map_add' := fun x y => Subtype.ext (map_add (E i1) x.val y.val)
        map_smul' := fun c x => Subtype.ext (map_smul (E i1) c x.val) }
    have hdim_two : Module.finrank L V = 2 * Module.finrank L (LinearMap.range P) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker P
      rw [hkerP, ← eqvPQ.finrank_eq] at hrn
      omega
    -- Construct `2 * m` anticommuting involutions on `range P` via `ι • (E 1 ∘ E (s + 2))`
    let idxShift (s : Fin (2 * m)) : Fin (2 * (m + 1)) := ⟨s.val + 2, by omega⟩
    have hsh_ne_i0 : ∀ s : Fin (2 * m), idxShift s ≠ i0 :=
      fun s h => by have hv : s.val + 2 = 0 := congrArg Fin.val h; omega
    have hsh_ne_i1 : ∀ s : Fin (2 * m), idxShift s ≠ i1 :=
      fun s h => by have hv : s.val + 2 = 1 := congrArg Fin.val h; omega
    let F_big (s : Fin (2 * m)) : V →ₗ[L] V := ι • (E i1 ∘ₗ E (idxShift s))
    have hF_comm_P : ∀ (s : Fin (2 * m)) (v : V), F_big s (P v) = P (F_big s v) := by
      intro s v
      have hs0_anti := fun w => eq_neg_of_add_eq_zero_right (by
        simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] using
          LinearMap.congr_fun (hanti (idxShift s) i0 (hsh_ne_i0 s)) w)
      have h10_anti := fun w => eq_neg_of_add_eq_zero_right (by
        simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] using
          LinearMap.congr_fun (hanti i1 i0 h01_ne.symm) w)
      simp only [F_big, P, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.id_apply, map_smul, map_add, hs0_anti, map_neg, h10_anti, neg_neg]
      rw [← smul_add, smul_comm]
    let F_sub (s : Fin (2 * m)) : LinearMap.range P →ₗ[L] LinearMap.range P :=
      { toFun := fun x => ⟨F_big s x.val, by
          obtain ⟨v, hv⟩ := x.property
          rw [← hv]
          exact ⟨F_big s v, (hF_comm_P s v).symm⟩⟩
        map_add' := fun x y => Subtype.ext (map_add (F_big s) x.val y.val)
        map_smul' := fun c x => Subtype.ext (map_smul (F_big s) c x.val) }
    have hF_sq : ∀ s : Fin (2 * m), F_sub s ∘ₗ F_sub s = LinearMap.id := by
      intro s
      ext ⟨x, hx⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, F_sub, LinearMap.coe_mk, AddHom.coe_mk,
        F_big, LinearMap.smul_apply, map_smul, smul_smul, hι2]
      have hanti_s1 := LinearMap.congr_fun (hanti (idxShift s) i1 (hsh_ne_i1 s)) (E (idxShift s) x)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hanti_s1
      have hswap : E (idxShift s) (E i1 (E (idxShift s) x)) =
          - E i1 (E (idxShift s) (E (idxShift s) x)) := eq_neg_of_add_eq_zero_left hanti_s1
      have hEs_x : E (idxShift s) (E (idxShift s) x) = x := LinearMap.congr_fun (hsq (idxShift s)) x
      rw [hswap, hEs_x, map_neg, hE1_apply, neg_smul, one_smul, neg_neg]
    have hF_anti : ∀ s t : Fin (2 * m), s ≠ t → F_sub s ∘ₗ F_sub t + F_sub t ∘ₗ F_sub s = 0 := by
      intro s t hst
      ext ⟨x, hx⟩
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
        Submodule.coe_add, ZeroMemClass.coe_zero, F_sub, LinearMap.coe_mk, AddHom.coe_mk, F_big,
        LinearMap.smul_apply, map_smul, smul_smul, hι2]
      have hst_sh : idxShift s ≠ idxShift t := fun h => hst (Fin.ext (by
        have hv : s.val + 2 = t.val + 2 := congrArg Fin.val h; omega))
      have hs_swap : E (idxShift s) (E i1 (E (idxShift t) x)) =
          - E i1 (E (idxShift s) (E (idxShift t) x)) :=
        eq_neg_of_add_eq_zero_left (by
          simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] using
            LinearMap.congr_fun (hanti (idxShift s) i1 (hsh_ne_i1 s)) (E (idxShift t) x))
      have ht_swap : E (idxShift t) (E i1 (E (idxShift s) x)) =
          - E i1 (E (idxShift t) (E (idxShift s) x)) :=
        eq_neg_of_add_eq_zero_left (by
          simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] using
            LinearMap.congr_fun (hanti (idxShift t) i1 (hsh_ne_i1 t)) (E (idxShift s) x))
      rw [hs_swap, ht_swap, map_neg, map_neg, hE1_apply, hE1_apply]
      have hst_anti := LinearMap.congr_fun (hanti (idxShift s) (idxShift t) hst_sh) x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hst_anti
      rw [neg_smul, one_smul, neg_neg, neg_smul, one_smul, neg_neg]
      exact hst_anti
    have hdvd_sub := two_pow_dvd_finrank_of_anticomm_involutions h2 m F_sub hF_sq hF_anti
    rw [hdim_two, Nat.pow_succ, mul_comm (2 ^ m) 2]
    exact mul_dvd_mul_left 2 hdvd_sub

/-- Characteristic-free hyperbolic subspace-splitting induction: if `2 * m` nilpotent linear maps
(`Γ_a ^ 2 = 0`) satisfy `Γ_a ∘ Γ_b + Γ_b ∘ Γ_a = δ_{a, weylPairSwap (m - 1) b} • id` in `m`
disjoint pairs on `W`, then `2 ^ m ∣ finrank L W`. -/
private theorem two_pow_dvd_finrank_of_hyperbolic_pairs {L : Type*} [Field L] :
    ∀ (m : ℕ) {W : Type*} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
      (Γ₁ Γ₂ : Fin m → W →ₗ[L] W),
      (∀ r, Γ₁ r ∘ₗ Γ₁ r = 0) →
      (∀ r, Γ₂ r ∘ₗ Γ₂ r = 0) →
      (∀ r, Γ₁ r ∘ₗ Γ₂ r + Γ₂ r ∘ₗ Γ₁ r = LinearMap.id) →
      (∀ r s, r ≠ s → Γ₁ r ∘ₗ Γ₁ s + Γ₁ s ∘ₗ Γ₁ r = 0) →
      (∀ r s, r ≠ s → Γ₂ r ∘ₗ Γ₂ s + Γ₂ s ∘ₗ Γ₂ r = 0) →
      (∀ r s, r ≠ s → Γ₁ r ∘ₗ Γ₂ s + Γ₂ s ∘ₗ Γ₁ r = 0) →
      2 ^ m ∣ Module.finrank L W
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => one_dvd _
  | m + 1, W, _, _, _, Γ₁, Γ₂, hsq₁, hsq₂, hpair, h₁₁, h₂₂, h₁₂ => by
    let r0 : Fin (m + 1) := ⟨m, by omega⟩
    let P : W →ₗ[L] W := Γ₁ r0 ∘ₗ Γ₂ r0
    let Q : W →ₗ[L] W := Γ₂ r0 ∘ₗ Γ₁ r0
    have hPQ_sum : ∀ w : W, P w + Q w = w :=
      fun w => LinearMap.congr_fun (hpair r0) w
    have hPQ_zero : ∀ w : W, P (Q w) = 0 := fun w => by
      simp only [P, Q, LinearMap.comp_apply]
      have hz := LinearMap.congr_fun (hsq₂ r0) (Γ₁ r0 w)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hz
      rw [hz, map_zero]
    have hkerP : LinearMap.ker P = LinearMap.range Q := by
      ext w
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      refine ⟨fun hw => ⟨w, ?_⟩, fun ⟨v, hv⟩ => hv ▸ hPQ_zero v⟩
      have := hPQ_sum w
      rw [hw, zero_add] at this
      exact this
    have hΓ2_P : ∀ w : W, Γ₂ r0 (P w) = Q (Γ₂ r0 w) := fun w => rfl
    have hΓ1_Q : ∀ w : W, Γ₁ r0 (Q w) = P (Γ₁ r0 w) := fun w => rfl
    let eqvPQ : LinearMap.range P ≃ₗ[L] LinearMap.range Q :=
      { toFun := fun x => ⟨Γ₂ r0 x.val, by
          obtain ⟨w, hw⟩ := x.property
          exact ⟨Γ₂ r0 w, (hΓ2_P w).symm.trans (congrArg (Γ₂ r0) hw)⟩⟩
        invFun := fun y => ⟨Γ₁ r0 y.val, by
          obtain ⟨w, hw⟩ := y.property
          exact ⟨Γ₁ r0 w, (hΓ1_Q w).symm.trans (congrArg (Γ₁ r0) hw)⟩⟩
        left_inv := fun ⟨x, ⟨w, hw⟩⟩ => Subtype.ext (by
          change P x = x
          have := congrArg P (hPQ_sum w)
          rw [map_add, hPQ_zero, add_zero, hw] at this
          exact this)
        right_inv := fun ⟨y, ⟨w, hw⟩⟩ => Subtype.ext (by
          change Q y = y
          have hQP0 : Q (P w) = 0 := by
            simp only [P, Q, LinearMap.comp_apply]
            have hz := LinearMap.congr_fun (hsq₁ r0) (Γ₂ r0 w)
            simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hz
            rw [hz, map_zero]
          have := congrArg Q (hPQ_sum w)
          rw [map_add, hQP0, zero_add, hw] at this
          exact this)
        map_add' := fun x y => Subtype.ext (map_add (Γ₂ r0) x.val y.val)
        map_smul' := fun c x => Subtype.ext (map_smul (Γ₂ r0) c x.val) }
    have hdim_two : Module.finrank L W = 2 * Module.finrank L (LinearMap.range P) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker P
      rw [hkerP, ← eqvPQ.finrank_eq] at hrn
      omega
    let sh (s : Fin m) : Fin (m + 1) := ⟨s.val, by omega⟩
    have hsh_ne : ∀ s : Fin m, sh s ≠ r0 := fun s h => by
      have hv : s.val = m := congrArg Fin.val h; omega
    have hcomm₁ : ∀ (s : Fin m) (w : W), Γ₁ (sh s) (P w) = P (Γ₁ (sh s) w) := fun s w => by
      simp only [P, LinearMap.comp_apply]
      have ha1 := eq_neg_of_add_eq_zero_left (by
        simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] using
          LinearMap.congr_fun (h₁₁ (sh s) r0 (hsh_ne s)) (Γ₂ r0 w))
      have ha2 := eq_neg_of_add_eq_zero_left (by
        simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] using
          LinearMap.congr_fun (h₁₂ (sh s) r0 (hsh_ne s)) w)
      rw [ha1, ha2, map_neg, neg_neg]
    have hcomm₂ : ∀ (s : Fin m) (w : W), Γ₂ (sh s) (P w) = P (Γ₂ (sh s) w) := fun s w => by
      simp only [P, LinearMap.comp_apply]
      have ha1 := eq_neg_of_add_eq_zero_right (by
        simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] using
          LinearMap.congr_fun (h₁₂ r0 (sh s) (hsh_ne s).symm) (Γ₂ r0 w))
      have ha2 := eq_neg_of_add_eq_zero_left (by
        simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] using
          LinearMap.congr_fun (h₂₂ (sh s) r0 (hsh_ne s)) w)
      rw [ha1, ha2, map_neg, neg_neg]
    let G₁ (s : Fin m) : LinearMap.range P →ₗ[L] LinearMap.range P :=
      { toFun := fun x => ⟨Γ₁ (sh s) x.val, by
          obtain ⟨w, hw⟩ := x.property; rw [← hw]; exact ⟨_, (hcomm₁ s w).symm⟩⟩
        map_add' := fun x y => Subtype.ext (map_add _ x.val y.val)
        map_smul' := fun c x => Subtype.ext (map_smul _ c x.val) }
    let G₂ (s : Fin m) : LinearMap.range P →ₗ[L] LinearMap.range P :=
      { toFun := fun x => ⟨Γ₂ (sh s) x.val, by
          obtain ⟨w, hw⟩ := x.property; rw [← hw]; exact ⟨_, (hcomm₂ s w).symm⟩⟩
        map_add' := fun x y => Subtype.ext (map_add _ x.val y.val)
        map_smul' := fun c x => Subtype.ext (map_smul _ c x.val) }
    have hsh_inj : ∀ s t : Fin m, s ≠ t → sh s ≠ sh t := fun s t hst h =>
      hst (Fin.ext (by simpa [sh] using congrArg Fin.val h))
    have hdvd_sub := two_pow_dvd_finrank_of_hyperbolic_pairs m G₁ G₂
      (fun s => by ext ⟨x, _⟩; exact LinearMap.congr_fun (hsq₁ (sh s)) x)
      (fun s => by ext ⟨x, _⟩; exact LinearMap.congr_fun (hsq₂ (sh s)) x)
      (fun s => by ext ⟨x, _⟩; exact LinearMap.congr_fun (hpair (sh s)) x)
      (fun s t hst => by
        ext ⟨x, _⟩; exact LinearMap.congr_fun (h₁₁ (sh s) (sh t) (hsh_inj s t hst)) x)
      (fun s t hst => by
        ext ⟨x, _⟩; exact LinearMap.congr_fun (h₂₂ (sh s) (sh t) (hsh_inj s t hst)) x)
      (fun s t hst => by
        ext ⟨x, _⟩; exact LinearMap.congr_fun (h₁₂ (sh s) (sh t) (hsh_inj s t hst)) x)
    rw [hdim_two, Nat.pow_succ, mul_comm (2 ^ m) 2]
    exact mul_dvd_mul_left 2 hdvd_sub

/-! ### Section 3: Exact Clifford Split Classification (`2 ≠ 0` and `CharP L 2`) -/

private theorem exists_ortho_two_basis {L : Type*} [Field L] [IsAlgClosed L]
    (h2 : (2 : L) ≠ 0) {dY : ℕ} {B : Matrix (Fin dY) (Fin dY) L}
    (hB_symm : B.IsSymm) (hB_unit : IsUnit B.det) :
    ∃ e : Fin dY → (Fin dY → L),
      ∀ a b : Fin dY, dotProduct (e a) (B.mulVec (e b)) = if a = b then 2 else 0 := by
  have : Invertible (2 : L) := invertibleOfNonzero h2
  let BF : LinearMap.BilinForm L (Fin dY → L) := B.toBilin'
  have hBF_symm : BF.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hB_symm
  obtain ⟨v₀, hv₀⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hBF_symm)
  let b : Module.Basis (Fin dY) L (Fin dY → L) :=
    v₀.reindex (finCongr (Module.finrank_fin_fun L))
  have hb_ortho : ∀ i j : Fin dY, i ≠ j → dotProduct (b i) (B.mulVec (b j)) = 0 := by
    intro i j hij
    have hne : (finCongr (Module.finrank_fin_fun L)).symm i ≠
        (finCongr (Module.finrank_fin_fun L)).symm j :=
      fun h => hij ((finCongr (Module.finrank_fin_fun L)).symm.injective h)
    have ho : BF (v₀ ((finCongr (Module.finrank_fin_fun L)).symm i))
        (v₀ ((finCongr (Module.finrank_fin_fun L)).symm j)) = 0 := hv₀ hne
    simpa only [b, Module.Basis.reindex_apply, BF, toBilin'_apply'] using ho
  have hb_diag_ne : ∀ i : Fin dY, dotProduct (b i) (B.mulVec (b i)) ≠ 0 := by
    intro i hzero
    have hall : ∀ w : Fin dY → L, dotProduct w (B.mulVec (b i)) = 0 := by
      intro w
      rw [← b.sum_repr w, sum_dotProduct]
      refine sum_eq_zero fun j _ => ?_
      rw [smul_dotProduct, smul_eq_mul]
      by_cases hij : j = i
      · subst hij; rw [hzero, mul_zero]
      · have hcomm : dotProduct (b j) (B.mulVec (b i)) = dotProduct (b i) (B.mulVec (b j)) := by
          simpa only [BF, toBilin'_apply'] using hBF_symm.eq (b j) (b i)
        rw [hcomm, hb_ortho i j (Ne.symm hij), mul_zero]
    have hBbi : B.mulVec (b i) = 0 := by
      funext k
      have hk := hall (Pi.single k 1)
      simpa using hk
    have hbi0 : b i = 0 := by
      have := congrArg B⁻¹.mulVec hBbi
      rwa [mulVec_mulVec, nonsing_inv_mul _ hB_unit, one_mulVec, mulVec_zero] at this
    exact b.ne_zero i hbi0
  have hex_c : ∀ i : Fin dY, ∃ c : L, c ^ 2 = 2 / dotProduct (b i) (B.mulVec (b i)) :=
    fun i => IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2)
  choose c hc using hex_c
  refine ⟨fun i => c i • b i, fun i j => ?_⟩
  rw [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hne := hb_diag_ne i
    have hc2 := hc i
    calc c i * (c i * dotProduct (b i) (B.mulVec (b i)))
        = c i ^ 2 * dotProduct (b i) (B.mulVec (b i)) := by ring
      _ = 2 := by rw [hc2, div_mul_cancel₀ _ hne]
      _ = if i = i then 2 else 0 := by simp
  · rw [hb_ortho i j hij, mul_zero, mul_zero, ite_eq_right hij]

private theorem bilinear_sum_symm {L : Type*} [CommRing L] {n dX : ℕ}
    (S_mat St_mat : Fin n → Matrix (Fin dX) (Fin dX) L) (y y' : Fin n → L) :
    (∑ a, y a • S_mat a) * (∑ b, y' b • St_mat b) +
      (∑ b, y' b • S_mat b) * (∑ a, y a • St_mat a) =
      ∑ a, ∑ b, (y a * y' b) • (S_mat a * St_mat b + S_mat b * St_mat a) := by
  have h1 : (∑ a, y a • S_mat a) * (∑ b, y' b • St_mat b) =
      ∑ a, ∑ b, (y a * y' b) • (S_mat a * St_mat b) := by
    rw [Finset.sum_mul]
    exact sum_congr rfl fun a _ => by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun b _ => by rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h2 : (∑ b, y' b • S_mat b) * (∑ a, y a • St_mat a) =
      ∑ a, ∑ b, (y a * y' b) • (S_mat b * St_mat a) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun a _ => by
      rw [Finset.sum_mul]
      exact sum_congr rfl fun b _ => by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (y' b) (y a)]
  rw [h1, h2, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun b _ => (smul_add _ _ _).symm

/-- **Exact Clifford Split Classification (`(2 : L) ≠ 0`):**
Over an algebraically closed field `L` with `(2 : L) ≠ 0`, linear maps
`S, St : (Fin dY → L) →ₗ[L] Matrix (Fin dX) (Fin dX) L` (`1 ≤ dY`, any `dX : ℕ`) satisfying
`S y * St y' + S y' * St y = (dotProduct y (B.mulVec y')) • 1` for a symmetric invertible matrix
`B` exist if and only if `(Even dY ∧ 2 ^ (dY / 2 - 1) ∣ dX) ∨ (Odd dY ∧ 2 ^ (dY / 2) ∣ dX)`. -/
theorem exists_cliffordSplit_iff_two_pow_dvd {L : Type*} [Field L] [IsAlgClosed L]
    (h2 : (2 : L) ≠ 0) {dX dY : ℕ} (hdY : 1 ≤ dY) :
    (∃ (S St : (Fin dY → L) →ₗ[L] Matrix (Fin dX) (Fin dX) L)
        (B : Matrix (Fin dY) (Fin dY) L),
        B.IsSymm ∧ IsUnit B.det ∧
        ∀ y y' : Fin dY → L,
          S y * St y' + S y' * St y =
            (dotProduct y (B.mulVec y')) • (1 : Matrix (Fin dX) (Fin dX) L)) ↔
      (Even dY ∧ 2 ^ (dY / 2 - 1) ∣ dX) ∨ (Odd dY ∧ 2 ^ (dY / 2) ∣ dX) := by
  constructor
  · rintro ⟨S, St, B, hB_symm, hB_unit, hcliff⟩
    obtain ⟨e, he⟩ := exists_ortho_two_basis h2 hB_symm hB_unit
    let A (a : Fin dY) : Matrix (Fin dX) (Fin dX) L := S (e a)
    let At (a : Fin dY) : Matrix (Fin dX) (Fin dX) L := St (e a)
    have hAB_one : ∀ a : Fin dY, A a * At a = 1 := fun a => by
      have h := hcliff (e a) (e a)
      rw [he a a, ite_eq_left rfl, ← two_smul L (S (e a) * St (e a))] at h
      have hsm := congrArg ((2⁻¹ : L) • ·) h
      simpa only [A, At, smul_smul, inv_mul_cancel₀ h2, one_smul] using hsm
    have hBA_one : ∀ a : Fin dY, At a * A a = 1 :=
      fun a => mul_eq_one_comm.mp (hAB_one a)
    have hAB_anti : ∀ a b : Fin dY, a ≠ b → A a * At b + A b * At a = 0 := fun a b hab => by
      have h := hcliff (e a) (e b)
      rwa [he a b, ite_eq_right hab, zero_smul] at h
    have hBA_anti : ∀ a b : Fin dY, a ≠ b → At a * A b + At b * A a = 0 := fun a b hab => by
      have hsum_one : (A a + A b) * ((2⁻¹ : L) • (At a + At b)) = 1 := by
        rw [mul_smul_comm, add_mul, mul_add, mul_add, hAB_one a, hAB_one b]
        have hab0 := hAB_anti a b hab
        have hrew : (1 + A a * At b + (A b * At a + 1) : Matrix (Fin dX) (Fin dX) L) =
            (2 : L) • 1 + (A a * At b + A b * At a) := by
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hrew, hab0, add_zero, smul_smul, inv_mul_cancel₀ h2, one_smul]
      have hflip := mul_eq_one_comm.mp hsum_one
      have h2_eq : (At a + At b) * (A a + A b) = (2 : L) • 1 := by
        have := congrArg ((2 : L) • ·) hflip
        simpa only [smul_mul_assoc, smul_smul, mul_inv_cancel₀ h2, one_smul] using this
      rw [add_mul, mul_add, mul_add, hBA_one a, hBA_one b] at h2_eq
      ext i j
      have hij := congrFun (congrFun h2_eq i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
      linear_combination hij
    -- Build `dY - 1` pairwise anticommuting involutions `ι • (At 0 * A (j + 1))`
    obtain ⟨ι, hι_sq⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) (by decide : 0 < 2)
    have hι2 : ι * ι = -1 := by simpa [sq] using hι_sq
    let a0 : Fin dY := ⟨0, hdY⟩
    let sh (j : Fin (dY - 1)) : Fin dY := ⟨j.val + 1, by omega⟩
    have hsh_ne0 : ∀ j : Fin (dY - 1), sh j ≠ a0 := fun j h => by
      have hv : j.val + 1 = 0 := congrArg Fin.val h; omega
    let Emat (j : Fin (dY - 1)) : Matrix (Fin dX) (Fin dX) L := ι • (At a0 * A (sh j))
    have hEmat_sq : ∀ j : Fin (dY - 1), Emat j * Emat j = 1 := fun j => by
      dsimp only [Emat]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hι2]
      have hswap : A (sh j) * At a0 = - (A a0 * At (sh j)) :=
        eq_neg_of_add_eq_zero_left (hAB_anti (sh j) a0 (hsh_ne0 j))
      have hassoc : At a0 * A (sh j) * (At a0 * A (sh j)) =
          At a0 * (A (sh j) * At a0) * A (sh j) := by simp only [Matrix.mul_assoc]
      rw [hassoc, hswap, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hBA_one a0,
        Matrix.one_mul, hBA_one (sh j), neg_smul, one_smul, neg_neg]
    have hEmat_anti : ∀ j l : Fin (dY - 1), j ≠ l → Emat j * Emat l + Emat l * Emat j = 0 := by
      intro j l hjl
      have hsh_jl : sh j ≠ sh l := fun h => hjl (Fin.ext (by
        have := congrArg Fin.val h; dsimp [sh] at this; omega))
      have hprod : ∀ u v : Fin (dY - 1),
          (At a0 * A (sh u)) * (At a0 * A (sh v)) = - (At (sh u) * A (sh v)) := fun u v => by
        have hswap : A (sh u) * At a0 = - (A a0 * At (sh u)) :=
          eq_neg_of_add_eq_zero_left (hAB_anti (sh u) a0 (hsh_ne0 u))
        calc (At a0 * A (sh u)) * (At a0 * A (sh v))
            = At a0 * (A (sh u) * At a0) * A (sh v) := by simp only [Matrix.mul_assoc]
          _ = - (At (sh u) * A (sh v)) := by
              rw [hswap, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hBA_one a0,
                Matrix.one_mul]
      dsimp only [Emat]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hι2,
        hprod j l, hprod l j, neg_smul, one_smul, neg_neg, neg_smul, one_smul, neg_neg]
      exact hBA_anti (sh j) (sh l) hsh_jl
    have hdvd_pair : ∀ m : ℕ, 2 * m ≤ dY - 1 → 2 ^ m ∣ dX := fun m hm => by
      let E_lin (s : Fin (2 * m)) : (Fin dX → L) →ₗ[L] (Fin dX → L) :=
        Matrix.mulVecLin (Emat ⟨s.val, by omega⟩)
      have hsq_lin : ∀ s : Fin (2 * m), E_lin s ∘ₗ E_lin s = LinearMap.id := fun s => by
        dsimp only [E_lin]
        rw [← Matrix.mulVecLin_mul, hEmat_sq, Matrix.mulVecLin_one]
      have hanti_lin : ∀ s t : Fin (2 * m), s ≠ t →
          E_lin s ∘ₗ E_lin t + E_lin t ∘ₗ E_lin s = 0 := fun s t hst => by
        have hne : (⟨s.val, by omega⟩ : Fin (dY - 1)) ≠ ⟨t.val, by omega⟩ :=
          fun h => hst (Fin.ext (by simpa using congrArg Fin.val h))
        dsimp only [E_lin]
        rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, ← map_add, hEmat_anti _ _ hne,
          map_zero]
      have hdvd := two_pow_dvd_finrank_of_anticomm_involutions h2 m E_lin hsq_lin hanti_lin
      rwa [Module.finrank_fin_fun L] at hdvd
    rcases Nat.even_or_odd dY with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine Or.inl ⟨⟨k, hk⟩, ?_⟩
      have hk1 : 1 ≤ k := by omega
      have hdiv : dY / 2 - 1 = k - 1 := by omega
      rw [hdiv]
      exact hdvd_pair (k - 1) (by omega)
    · refine Or.inr ⟨⟨k, hk⟩, ?_⟩
      have hdiv : dY / 2 = k := by omega
      rw [hdiv]
      exact hdvd_pair k (by omega)
  · rintro (⟨⟨k, hk⟩, hdvd⟩ | ⟨⟨k, hk⟩, hdvd⟩)
    · -- Even `dY = 2 * k`: `k ≥ 1`, `m := k - 1`, `dY = 2 * m + 2`, `2 ^ m ∣ dX`
      have hk1 : 1 ≤ k := by omega
      let m := k - 1
      have hm_div : dY / 2 - 1 = m := by omega
      rw [hm_div] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hdY_eq : dY = 2 * m + 2 := by omega
      subst hdY_eq
      let S₀ := (weylSpinorPair m).1
      let St₀ := (weylSpinorPair m).2
      have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      let S_mat (a : Fin (2 * m + 2)) : Matrix (Fin dX) (Fin dX) L :=
        blockRepeat q hq hpow_pos ((S₀ a).map (Int.castRingHom L))
      let St_mat (a : Fin (2 * m + 2)) : Matrix (Fin dX) (Fin dX) L :=
        blockRepeat q hq hpow_pos ((St₀ a).map (Int.castRingHom L))
      let S_lin : (Fin (2 * m + 2) → L) →ₗ[L] Matrix (Fin dX) (Fin dX) L :=
        { toFun := fun y => ∑ a, y a • S_mat a
          map_add' := fun y₁ y₂ => by simp only [Pi.add_apply, add_smul, sum_add_distrib]
          map_smul' := fun c y => by
            simp only [Pi.smul_apply, smul_assoc, ← smul_sum, RingHom.id_apply] }
      let St_lin : (Fin (2 * m + 2) → L) →ₗ[L] Matrix (Fin dX) (Fin dX) L :=
        { toFun := fun y => ∑ a, y a • St_mat a
          map_add' := fun y₁ y₂ => by simp only [Pi.add_apply, add_smul, sum_add_distrib]
          map_smul' := fun c y => by
            simp only [Pi.smul_apply, smul_assoc, ← smul_sum, RingHom.id_apply] }
      let B : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) L :=
        of fun a b => if a = weylPairSwap m b then 1 else 0
      have hB_symm : B.IsSymm := by
        ext a b
        dsimp only [transpose_apply, B, of_apply]
        have hiff : b = weylPairSwap m a ↔ a = weylPairSwap m b :=
          ⟨fun h => by rw [h, weylPairSwap_involutive], fun h => by rw [h, weylPairSwap_involutive]⟩
        by_cases h : a = weylPairSwap m b
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      have hBB : B * B = 1 := by
        ext a c
        rw [Matrix.mul_apply, Matrix.one_apply]
        dsimp only [B, of_apply]
        rw [sum_eq_single (weylPairSwap m a)]
        · rw [ite_eq_left (weylPairSwap_involutive m a).symm, one_mul]
          have hiff : weylPairSwap m a = weylPairSwap m c ↔ a = c :=
            ⟨fun h => by simpa using congrArg (weylPairSwap m) h, fun h => h ▸ rfl⟩
          by_cases hac : a = c
          · rw [ite_eq_left (hiff.mpr hac), ite_eq_left hac]
          · rw [ite_eq_right (mt hiff.mp hac), ite_eq_right hac]
        · intro b _ hb
          have hne : a ≠ weylPairSwap m b := fun h => hb (by rw [h, weylPairSwap_involutive])
          rw [ite_eq_right hne, zero_mul]
        · simp
      have hB_unit : IsUnit B.det :=
        isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← det_mul, hBB, det_one]⟩
      have hbasis_anti : ∀ a b : Fin (2 * m + 2),
          S_mat a * St_mat b + S_mat b * St_mat a = B a b • 1 := fun a b => by
        dsimp only [S_mat, St_mat, B, of_apply]
        rw [blockRepeat_mul, blockRepeat_mul, ← blockRepeat_add, ← Matrix.map_mul,
          ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), (weylSpinorPair_anticomm m a b).1]
        by_cases h : a = weylPairSwap m b
        · simp only [h, ↓reduceIte, one_smul]
          have hmap1 : (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ).map (Int.castRingHom L) = 1 := by
            ext i j; simp [Matrix.one_apply]
          rw [hmap1, blockRepeat_one]
        · simp only [h, ↓reduceIte, zero_smul]
          have hmap0 : (0 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ).map (Int.castRingHom L) = 0 := by
            ext i j; simp
          rw [hmap0, blockRepeat_zero]
      refine ⟨S_lin, St_lin, B, hB_symm, hB_unit, fun y y' => ?_⟩
      dsimp only [S_lin, St_lin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [bilinear_sum_symm]
      calc (∑ a, ∑ b, (y a * y' b) • (S_mat a * St_mat b + S_mat b * St_mat a))
          = ∑ a, ∑ b, (y a * B a b * y' b) • (1 : Matrix (Fin dX) (Fin dX) L) :=
            sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
              rw [hbasis_anti a b, smul_smul]; congr 1; ring
        _ = (dotProduct y (B.mulVec y')) • (1 : Matrix (Fin dX) (Fin dX) L) := by
            simp only [← sum_smul]
            congr 1
            simp only [dotProduct, mulVec]
            exact sum_congr rfl fun a _ => by
              rw [Finset.mul_sum]
              exact sum_congr rfl fun b _ => by ring
    · -- Odd `dY = 2 * k + 1`: `2 ^ k ∣ dX`, restrict `weylSpinorPair k` via `e_{2k} + e_{2k+1}`
      have hk_div : dY / 2 = k := by omega
      rw [hk_div] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hdY_eq : dY = 2 * k + 1 := by omega
      subst hdY_eq
      let S₀ := (weylSpinorPair k).1
      let St₀ := (weylSpinorPair k).2
      have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      let iLastL : Fin (2 * k + 2) := ⟨2 * k, by omega⟩
      let iLastR : Fin (2 * k + 2) := ⟨2 * k + 1, by omega⟩
      let S_base (a : Fin (2 * k + 1)) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ :=
        if ha : a.val < 2 * k then S₀ ⟨a.val, by omega⟩ else S₀ iLastL + S₀ iLastR
      let St_base (a : Fin (2 * k + 1)) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ :=
        if ha : a.val < 2 * k then St₀ ⟨a.val, by omega⟩ else St₀ iLastL + St₀ iLastR
      let S_mat (a : Fin (2 * k + 1)) : Matrix (Fin dX) (Fin dX) L :=
        blockRepeat q hq hpow_pos ((S_base a).map (Int.castRingHom L))
      let St_mat (a : Fin (2 * k + 1)) : Matrix (Fin dX) (Fin dX) L :=
        blockRepeat q hq hpow_pos ((St_base a).map (Int.castRingHom L))
      let S_lin : (Fin (2 * k + 1) → L) →ₗ[L] Matrix (Fin dX) (Fin dX) L :=
        { toFun := fun y => ∑ a, y a • S_mat a
          map_add' := fun y₁ y₂ => by simp only [Pi.add_apply, add_smul, sum_add_distrib]
          map_smul' := fun c y => by
            simp only [Pi.smul_apply, smul_assoc, ← smul_sum, RingHom.id_apply] }
      let St_lin : (Fin (2 * k + 1) → L) →ₗ[L] Matrix (Fin dX) (Fin dX) L :=
        { toFun := fun y => ∑ a, y a • St_mat a
          map_add' := fun y₁ y₂ => by simp only [Pi.add_apply, add_smul, sum_add_distrib]
          map_smul' := fun c y => by
            simp only [Pi.smul_apply, smul_assoc, ← smul_sum, RingHom.id_apply] }
      let B : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) L :=
        of fun a b =>
          if ha : a.val < 2 * k then
            if hb : b.val < 2 * k then
              if (⟨a.val, by omega⟩ : Fin (2 * k + 2)) = weylPairSwap k ⟨b.val,
                  by omega⟩ then 1 else 0
            else 0
          else
            if hb : b.val < 2 * k then 0 else 2
      let B_inv : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) L :=
        of fun a b =>
          if ha : a.val < 2 * k then
            if hb : b.val < 2 * k then
              if (⟨a.val, by omega⟩ : Fin (2 * k + 2)) = weylPairSwap k ⟨b.val,
                  by omega⟩ then 1 else 0
            else 0
          else
            if hb : b.val < 2 * k then 0 else 2⁻¹
      have hswap_lt_2k : ∀ {b : Fin (2 * k + 1)} (hb : b.val < 2 * k),
          (weylPairSwap k ⟨b.val, by omega⟩).val < 2 * k := by
        intro b hb
        simp only [weylPairSwap, Nat.even_iff]
        split_ifs <;> omega
      have hB_symm : B.IsSymm := by
        ext a b
        dsimp only [transpose_apply, B, of_apply]
        by_cases ha : a.val < 2 * k <;> by_cases hb : b.val < 2 * k
        · simp only [ha, hb, ↓reduceDIte]
          have hiff : (⟨b.val, by omega⟩ : Fin (2 * k + 2)) = weylPairSwap k ⟨a.val, by omega⟩ ↔
              (⟨a.val, by omega⟩ : Fin (2 * k + 2)) = weylPairSwap k ⟨b.val, by omega⟩ :=
            ⟨fun h => by rw [h, weylPairSwap_involutive],
             fun h => by rw [h, weylPairSwap_involutive]⟩
          by_cases h : (⟨a.val, by omega⟩ : Fin (2 * k + 2)) = weylPairSwap k ⟨b.val, by omega⟩
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
      have hBB_inv : B * B_inv = 1 := by
        ext a c
        rw [Matrix.mul_apply, Matrix.one_apply]
        dsimp only [B, B_inv, of_apply]
        by_cases ha : a.val < 2 * k
        · simp only [ha, ↓reduceDIte]
          let b_sw : Fin (2 * k + 1) :=
            ⟨(weylPairSwap k ⟨a.val, by omega⟩).val, Nat.lt_succ_of_lt (hswap_lt_2k ha)⟩
          have hb_sw_lt : b_sw.val < 2 * k := hswap_lt_2k ha
          rw [sum_eq_single b_sw]
          · simp only [hb_sw_lt, ↓reduceDIte]
            have h1 : (⟨a.val, by omega⟩ : Fin (2 * k + 2)) =
                weylPairSwap k ⟨b_sw.val, by omega⟩ := by
              have hbw : (⟨b_sw.val, by omega⟩ : Fin (2 * k + 2)) =
                  weylPairSwap k ⟨a.val, by omega⟩ := Fin.ext rfl
              rw [hbw, weylPairSwap_involutive]
            rw [ite_eq_left h1, one_mul]
            by_cases hc : c.val < 2 * k
            · simp only [hc, ↓reduceDIte]
              have hiff : (⟨b_sw.val, by omega⟩ : Fin (2 * k + 2)) =
                  weylPairSwap k ⟨c.val, by omega⟩ ↔ a = c := by
                have hbw : (⟨b_sw.val, by omega⟩ : Fin (2 * k + 2)) =
                    weylPairSwap k ⟨a.val, by omega⟩ := Fin.ext rfl
                rw [hbw]
                exact ⟨fun h => Fin.ext (by
                    simpa using congrArg (fun z => (weylPairSwap k z).val) h),
                  fun h => by subst h; rfl⟩
              by_cases hac : a = c
              · rw [ite_eq_left (hiff.mpr hac), ite_eq_left hac]
              · rw [ite_eq_right (mt hiff.mp hac), ite_eq_right hac]
            · have hac : a ≠ c := fun h => hc (h ▸ ha)
              simp [hc, hac]
          · intro b _ hb_ne
            by_cases hb : b.val < 2 * k
            · simp only [hb, ↓reduceDIte]
              have hne : (⟨a.val, by omega⟩ : Fin (2 * k + 2)) ≠
                  weylPairSwap k ⟨b.val, by omega⟩ := fun h => hb_ne (Fin.ext (by
                have h2' := congrArg (weylPairSwap k) h
                rw [weylPairSwap_involutive] at h2'
                exact (congrArg Fin.val h2').symm))
              rw [ite_eq_right hne, zero_mul]
            · simp [hb]
          · simp
        · simp only [ha, ↓reduceDIte]
          let b_last : Fin (2 * k + 1) := ⟨2 * k, by omega⟩
          have ha_eq : a = b_last := Fin.ext (by dsimp [b_last]; omega)
          rw [sum_eq_single b_last]
          · have hnl : ¬ (b_last.val < 2 * k) := by dsimp [b_last]; omega
            simp only [hnl, ↓reduceDIte]
            by_cases hc : c.val < 2 * k
            · have hac : a ≠ c := fun h => ha (h.symm ▸ hc)
              simp [hc, hac]
            · have hac : a = c := Fin.ext (by omega)
              simp [hc, hac, mul_inv_cancel₀ h2]
          · intro b _ hb_ne
            have hb_lt : b.val < 2 * k := by
              by_contra hnb
              exact hb_ne (Fin.ext (by dsimp [b_last]; omega))
            simp [hb_lt]
          · simp
      have hB_unit : IsUnit B.det :=
        isUnit_iff_exists_inv.mpr ⟨B_inv.det, by rw [← det_mul, hBB_inv, det_one]⟩
      have hswap_lastL : weylPairSwap k iLastL = iLastR := by
        ext; dsimp only [weylPairSwap, iLastL, iLastR]
        have hev : Even (2 * k) := ⟨k, by ring⟩
        simp [hev]
      have hswap_lastR : weylPairSwap k iLastR = iLastL := by
        simpa only [weylPairSwap_involutive] using congrArg (weylPairSwap k) hswap_lastL.symm
      have hbase_anti : ∀ a b : Fin (2 * k + 1),
          ((S_base a * St_base b + S_base b * St_base a).map (Int.castRingHom L)) =
            B a b • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) L) := fun a b => by
        dsimp only [S_base, St_base, B, of_apply]
        by_cases ha : a.val < 2 * k <;> by_cases hb : b.val < 2 * k
        · simp only [ha, hb, ↓reduceDIte]
          rw [(weylSpinorPair_anticomm k ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).1]
          by_cases h : (⟨a.val, by omega⟩ : Fin (2 * k + 2)) = weylPairSwap k ⟨b.val, by omega⟩ <;>
            [ (ext i j; simp [h, Matrix.one_apply]); (ext i j; simp [h]) ]
        · simp only [ha, hb, ↓reduceDIte, zero_smul]
          have haL : (⟨a.val, by omega⟩ : Fin (2 * k + 2)) ≠ weylPairSwap k iLastL := by
            rw [hswap_lastL]; intro h; have := congrArg Fin.val h; dsimp [iLastR] at this; omega
          have haR : (⟨a.val, by omega⟩ : Fin (2 * k + 2)) ≠ weylPairSwap k iLastR := by
            rw [hswap_lastR]; intro h; have := congrArg Fin.val h; dsimp [iLastL] at this; omega
          have h1 := (weylSpinorPair_anticomm k ⟨a.val, by omega⟩ iLastL).1
          have h2' := (weylSpinorPair_anticomm k ⟨a.val, by omega⟩ iLastR).1
          rw [ite_eq_right haL] at h1
          rw [ite_eq_right haR] at h2'
          have hsum0 : S₀ ⟨a.val, by omega⟩ * (St₀ iLastL + St₀ iLastR) +
              (S₀ iLastL + S₀ iLastR) * St₀ ⟨a.val, by omega⟩ = 0 := by
            rw [mul_add, add_mul]
            ext i j
            have h1ij := congrFun (congrFun h1 i) j
            have h2ij := congrFun (congrFun h2' i) j
            simp only [Matrix.add_apply, Matrix.zero_apply] at h1ij h2ij ⊢
            linear_combination h1ij + h2ij
          rw [hsum0]; ext i j; simp
        · simp only [ha, hb, ↓reduceDIte, zero_smul]
          have hbL : (⟨b.val, by omega⟩ : Fin (2 * k + 2)) ≠ weylPairSwap k iLastL := by
            rw [hswap_lastL]; intro h; have := congrArg Fin.val h; dsimp [iLastR] at this; omega
          have hbR : (⟨b.val, by omega⟩ : Fin (2 * k + 2)) ≠ weylPairSwap k iLastR := by
            rw [hswap_lastR]; intro h; have := congrArg Fin.val h; dsimp [iLastL] at this; omega
          have h1 := (weylSpinorPair_anticomm k ⟨b.val, by omega⟩ iLastL).1
          have h2' := (weylSpinorPair_anticomm k ⟨b.val, by omega⟩ iLastR).1
          rw [ite_eq_right hbL] at h1
          rw [ite_eq_right hbR] at h2'
          have hsum0 : (S₀ iLastL + S₀ iLastR) * St₀ ⟨b.val, by omega⟩ +
              S₀ ⟨b.val, by omega⟩ * (St₀ iLastL + St₀ iLastR) = 0 := by
            rw [add_mul, mul_add]
            ext i j
            have h1ij := congrFun (congrFun h1 i) j
            have h2ij := congrFun (congrFun h2' i) j
            simp only [Matrix.add_apply, Matrix.zero_apply] at h1ij h2ij ⊢
            linear_combination h1ij + h2ij
          rw [hsum0]; ext i j; simp
        · simp only [ha, hb, ↓reduceDIte]
          have hLL := (weylSpinorPair_mul_self_zero k iLastL).1
          have hRR := (weylSpinorPair_mul_self_zero k iLastR).1
          have hLR := (weylSpinorPair_anticomm k iLastL iLastR).1
          rw [hswap_lastR, ite_eq_left rfl] at hLR
          have hprod1 : (S₀ iLastL + S₀ iLastR) * (St₀ iLastL + St₀ iLastR) = 1 := by
            rw [add_mul, mul_add, mul_add, hLL, hRR, zero_add, add_zero]
            exact hLR
          rw [hprod1]
          ext i j
          simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          by_cases hij : i = j <;> simp [hij]
      have hbasis_anti : ∀ a b : Fin (2 * k + 1),
          S_mat a * St_mat b + S_mat b * St_mat a = B a b • 1 := fun a b => by
        dsimp only [S_mat, St_mat]
        rw [blockRepeat_mul, blockRepeat_mul, ← blockRepeat_add, ← Matrix.map_mul,
          ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), hbase_anti a b]
        ext i j
        dsimp only [blockRepeat, of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hdiv : i.val / 2 ^ k = j.val / 2 ^ k
        · simp only [hdiv, ↓reduceIte, Fin.ext_iff]
          by_cases hmod : i.val % 2 ^ k = j.val % 2 ^ k
          · have hij : i.val = j.val := by
              rw [← Nat.div_add_mod i.val (2 ^ k), ← Nat.div_add_mod j.val (2 ^ k), hdiv, hmod]
            simp [hij]
          · have hij : i.val ≠ j.val := fun h => hmod (by rw [h])
            simp [hmod, hij]
        · have hij : i ≠ j := fun h => hdiv (by rw [h])
          simp [hdiv, hij]
      refine ⟨S_lin, St_lin, B, hB_symm, hB_unit, fun y y' => ?_⟩
      dsimp only [S_lin, St_lin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [bilinear_sum_symm]
      calc (∑ a, ∑ b, (y a * y' b) • (S_mat a * St_mat b + S_mat b * St_mat a))
          = ∑ a, ∑ b, (y a * B a b * y' b) • (1 : Matrix (Fin dX) (Fin dX) L) :=
            sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
              rw [hbasis_anti a b, smul_smul]; congr 1; ring
        _ = (dotProduct y (B.mulVec y')) • (1 : Matrix (Fin dX) (Fin dX) L) := by
            simp only [← sum_smul]
            congr 1
            simp only [dotProduct, mulVec]
            exact sum_congr rfl fun a _ => by
              rw [Finset.mul_sum]
              exact sum_congr rfl fun b _ => by ring

private theorem two_mul_lt_two_pow_sub_one (k : ℕ) (hk : 5 ≤ k) :
    2 * k < 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsub : 5 + m - 1 = m + 4 := by omega
  rw [hsub]
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.add_right_comm m 1 4, Nat.pow_succ]
    omega

/-- **Square-Dimension Clifford Split Classification (`d ∈ {1, 2, 4, 8}`):**
Over an algebraically closed field `L` with `(2 : L) ≠ 0` and `1 ≤ d`, a nondegenerate square
Clifford split on `(d, d)` exists if and only if `d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8`. -/
theorem exists_square_cliffordSplit_iff_mem {L : Type*} [Field L] [IsAlgClosed L]
    (h2 : (2 : L) ≠ 0) {d : ℕ} (hd : 1 ≤ d) :
    (∃ (S St : (Fin d → L) →ₗ[L] Matrix (Fin d) (Fin d) L)
        (B : Matrix (Fin d) (Fin d) L),
        B.IsSymm ∧ IsUnit B.det ∧
        ∀ y y' : Fin d → L,
          S y * St y' + S y' * St y =
            (dotProduct y (B.mulVec y')) • (1 : Matrix (Fin d) (Fin d) L)) ↔
      d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
  rw [exists_cliffordSplit_iff_two_pow_dvd h2 hd]
  constructor
  · rintro (⟨⟨k, hk⟩, hdvd⟩ | ⟨⟨k, hk⟩, hdvd⟩)
    · have hk1 : 1 ≤ k := by omega
      have hdiv : d / 2 - 1 = k - 1 := by omega
      rw [hdiv] at hdvd
      have hle : 2 ^ (k - 1) ≤ d := Nat.le_of_dvd hd hdvd
      have hk4 : k ≤ 4 := by
        by_contra hgt
        have hlt := two_mul_lt_two_pow_sub_one k (by omega)
        omega
      interval_cases k
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exfalso
        rw [show d = 6 by omega] at hdvd
        norm_num at hdvd
      · exact Or.inr (Or.inr (Or.inr (by omega)))
    · have hdiv : d / 2 = k := by omega
      rw [hdiv] at hdvd
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact Or.inl (by omega)
      · exfalso
        have h2_dvd : 2 ∣ 2 ^ k := ⟨2 ^ (k - 1), by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, mul_comm]⟩
        have h2_odd := dvd_trans h2_dvd hdvd
        omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inr ⟨⟨0, by decide⟩, by decide⟩
    · exact Or.inl ⟨⟨1, by decide⟩, by decide⟩
    · exact Or.inl ⟨⟨2, by decide⟩, by decide⟩
    · exact Or.inl ⟨⟨4, by decide⟩, by decide⟩

/-- **Characteristic-`2` Hyperbolic Even-Dimension Clifford Split Classification:**
Over an algebraically closed field `L` of characteristic `2` (`CharP L 2`) with `dY = 2 * m + 2`
(for arbitrary `dX : ℕ`, including `dX = 0` where `0 = 0` over `Matrix (Fin 0) (Fin 0) L` holds
vacuously and `2 ^ m ∣ 0`), linear maps
`S, St : (Fin (2 * m + 2) → L) →ₗ[L] Matrix (Fin dX) (Fin dX) L`
satisfying the isotropic condition `S (Pi.single a 1) * St (Pi.single a 1) = 0` on the hyperbolic
basis and `S y * St y' + S y' * St y = (∑ a, y a * y' (weylPairSwap m a)) • 1` exist if and only if
`2 ^ m ∣ dX`. -/
theorem exists_cliffordSplit_charTwo_even_iff_two_pow_dvd {L : Type*} [Field L] [IsAlgClosed L]
    [CharP L 2] {dX : ℕ} (m : ℕ) :
    (∃ (S St : (Fin (2 * m + 2) → L) →ₗ[L] Matrix (Fin dX) (Fin dX) L),
        (∀ a : Fin (2 * m + 2), S (Pi.single a 1) * St (Pi.single a 1) = 0) ∧
        ∀ y y' : Fin (2 * m + 2) → L,
          S y * St y' + S y' * St y =
            (∑ a : Fin (2 * m + 2), y a * y' (weylPairSwap m a)) •
              (1 : Matrix (Fin dX) (Fin dX) L)) ↔
      2 ^ m ∣ dX := by
  constructor
  · rintro ⟨S, St, hiso, hcliff⟩
    let e (a : Fin (2 * m + 2)) : Fin (2 * m + 2) → L := Pi.single a 1
    let A (a : Fin (2 * m + 2)) : Matrix (Fin dX) (Fin dX) L := S (e a)
    let At (a : Fin (2 * m + 2)) : Matrix (Fin dX) (Fin dX) L := St (e a)
    have hAB_pair : ∀ a b : Fin (2 * m + 2),
        A a * At b + A b * At a = if a = weylPairSwap m b then 1 else 0 := fun a b => by
      have h := hcliff (e a) (e b)
      have hsum : (∑ x : Fin (2 * m + 2), e a x * e b (weylPairSwap m x)) =
          if a = weylPairSwap m b then 1 else 0 := by
        rw [sum_eq_single a]
        · simp only [e, Pi.single_eq_same, one_mul]
          by_cases hab : weylPairSwap m a = b
          · subst hab
            rw [weylPairSwap_involutive, ite_eq_left rfl, Pi.single_eq_same]
          · have hne : a ≠ weylPairSwap m b := fun h => hab (by rw [h, weylPairSwap_involutive])
            rw [ite_eq_right hne, Pi.single_eq_of_ne hab]
        · intro x _ hxa
          simp [e, Pi.single_eq_of_ne hxa]
        · simp
      rw [hsum] at h
      by_cases hab : a = weylPairSwap m b <;> simpa [A, At, hab] using h
    -- Use `ω` with `ω ^ 2 + ω + 1 = 0` (`IsAlgClosed L`, `CharP L 2`) + `mul_eq_one_comm`
    let p : Polynomial L := Polynomial.X ^ 2 + Polynomial.X + 1
    have hp_deg : p.degree ≠ 0 := by
      have hd1 : (Polynomial.X ^ 2 + Polynomial.X : Polynomial L).degree = 2 := by
        rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> simp
      have hd2 : p.degree = 2 := by
        dsimp only [p]
        rw [Polynomial.degree_add_eq_left_of_degree_lt]
        · exact hd1
        · rw [hd1]; simp
      rw [hd2]; decide
    obtain ⟨ω, hω_root⟩ := IsAlgClosed.exists_root p hp_deg
    have hω_eq : ω ^ 2 + ω + 1 = 0 := by simpa [p, Polynomial.IsRoot] using hω_root
    have hchar2 : ∀ x : L, x + x = 0 := fun x => by
      have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
      calc x + x = 2 * x := (two_mul x).symm
        _ = 0 := by rw [h20, zero_mul]
    have hneg_eq : ∀ x : L, -x = x := fun x => neg_eq_iff_add_eq_zero.mpr (hchar2 x)
    have hmat_char2 : ∀ M : Matrix (Fin dX) (Fin dX) L, M + M = 0 := fun M => by
      ext i j; exact hchar2 (M i j)
    have hω_ne0 : ω ≠ 0 := fun h0 => by rw [h0] at hω_eq; norm_num at hω_eq
    have hω3 : ω ^ 3 = 1 := by
      have hm := congrArg (· * (ω + 1)) hω_eq
      have hexp : (ω ^ 2 + ω + 1) * (ω + 1) = ω ^ 3 + (ω ^ 2 + ω ^ 2) + (ω + ω) + 1 := by ring
      rw [zero_mul, hexp, hchar2 (ω ^ 2), hchar2 ω, add_zero, add_zero] at hm
      have := eq_neg_of_add_eq_zero_left hm
      rwa [hneg_eq] at this
    have hsum_coeff : (1 : L) + ω + ω ^ 2 = 0 := by
      linear_combination hω_eq
    have hsum_coeff' : (1 : L) + ω ^ 2 + ω = 0 := by
      linear_combination hω_eq
    have hflip_iso_pair : ∀ (U Ut V Vt : Matrix (Fin dX) (Fin dX) L),
        U * Ut = 0 → V * Vt = 0 → U * Vt + V * Ut = 1 →
        Ut * U = 0 ∧ Ut * V + Vt * U = 1 := by
      intro U Ut V Vt hU0 hV0 hUV1
      have hflip_t : ∀ t : L, t ≠ 0 →
          Ut * U + t • (Ut * V + Vt * U) + (t ^ 2) • (Vt * V) = t • 1 := by
        intro t ht
        have hmul_t : (U + t • V) * (t⁻¹ • (Ut + t • Vt)) = 1 := by
          rw [mul_smul_comm, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm,
            smul_mul_assoc, mul_smul_comm, smul_smul, hU0, hV0, smul_zero, zero_add,
            add_zero, ← smul_add, hUV1, smul_smul, inv_mul_cancel₀ ht, one_smul]
        have hrev := mul_eq_one_comm.mp hmul_t
        have hsc := congrArg (t • ·) hrev
        rw [smul_mul_assoc, smul_smul, mul_inv_cancel₀ ht, one_smul] at hsc
        rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
          mul_smul_comm, smul_smul, ← sq] at hsc
        ext i j
        have hij := congrFun (congrFun hsc i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
        linear_combination hij
      have hf1 := hflip_t 1 one_ne_zero
      simp only [one_smul, one_pow] at hf1
      have hfω := hflip_t ω hω_ne0
      have hfω2 := hflip_t (ω ^ 2) (pow_ne_zero 2 hω_ne0)
      have hω4 : (ω ^ 2) ^ 2 = ω := by
        calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
          _ = ω := by rw [hω3, one_mul]
      rw [hω4] at hfω2
      have hUtU_zero : Ut * U = 0 := by
        have htot := congrArg₂ (· + ·) (congrArg₂ (· + ·) hf1 hfω) hfω2
        ext i j
        have hij := congrFun (congrFun htot i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
        have hlin : (Ut * U) i j + (Ut * U) i j + (Ut * U) i j +
            (1 + ω + ω ^ 2) * ((Ut * V) i j + (Vt * U) i j) +
            (1 + ω ^ 2 + ω) * ((Vt * V) i j) = (1 + ω + ω ^ 2) * (1 : Matrix _ _ L) i j := by
          linear_combination hij
        rw [hchar2 ((Ut * U) i j), zero_add, hsum_coeff, hsum_coeff', zero_mul, zero_mul,
          zero_mul, add_zero, add_zero] at hlin
        exact hlin
      have hVtV_zero : Vt * V = 0 := by
        have h1' := congrArg ((ω ^ 2) • ·) hfω
        have h2' := congrArg (ω • ·) hfω2
        have htot := congrArg₂ (· + ·) (congrArg₂ (· + ·) hf1 h1') h2'
        ext i j
        have hij := congrFun (congrFun htot i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
        have hω3_val : ω ^ 2 * ω = 1 := by rw [← pow_succ, hω3]
        have hω3_val' : ω * ω ^ 2 = 1 := by rw [mul_comm, hω3_val]
        have hω4_val : ω ^ 2 * ω ^ 2 = ω := by simpa [sq] using hω4
        have hlin : (1 + ω ^ 2 + ω) * ((Ut * U) i j) +
            (1 + ω ^ 2 * ω + ω * ω ^ 2) * ((Ut * V) i j + (Vt * U) i j) +
            ((Vt * V) i j + (ω ^ 2 * ω ^ 2) * (Vt * V) i j + (ω * ω) * (Vt * V) i j) =
            (1 + ω ^ 2 * ω + ω * ω ^ 2) * (1 : Matrix _ _ L) i j := by
          linear_combination hij
        rw [hω3_val, hω3_val', hω4_val, ← sq, hchar2 (1 : L), zero_add, hsum_coeff', zero_mul,
          zero_add] at hlin
        have hc3 : (Vt * V) i j + ω * (Vt * V) i j + ω ^ 2 * (Vt * V) i j =
            (1 + ω + ω ^ 2) * (Vt * V) i j := by ring
        rw [hc3, hsum_coeff, zero_mul] at hlin
        have hpair_ij : (Ut * V) i j + (Vt * U) i j = (1 : Matrix _ _ L) i j := by
          linear_combination hlin
        have hf1_ij := congrFun (congrFun hf1 i) j
        simp only [Matrix.add_apply] at hf1_ij
        rw [hUtU_zero, Matrix.zero_apply, zero_add, hpair_ij] at hf1_ij
        have h0 : (Vt * V) i j = 0 := by linear_combination hf1_ij
        simpa only [Matrix.zero_apply] using h0
      refine ⟨hUtU_zero, ?_⟩
      rw [hUtU_zero, hVtV_zero, zero_add, add_zero] at hf1
      exact hf1
    have hBA_iso_and_pair : ∀ a : Fin (2 * m + 2),
        At a * A a = 0 ∧ At a * A (weylPairSwap m a) + At (weylPairSwap m a) * A a = 1 := fun a =>
      hflip_iso_pair (A a) (At a) (A (weylPairSwap m a)) (At (weylPairSwap m a))
        (hiso a) (hiso (weylPairSwap m a))
        (by simpa [weylPairSwap_involutive] using hAB_pair a (weylPairSwap m a))
    have hBA_anti_all : ∀ a c : Fin (2 * m + 2),
        At a * A c + At c * A a = if a = weylPairSwap m c then 1 else 0 := by
      intro a c
      by_cases hac : a = c
      · subst hac
        rw [ite_eq_right (weylPairSwap_ne_self m a).symm, hmat_char2]
      · by_cases hsw : a = weylPairSwap m c
        · subst hsw
          rw [ite_eq_left rfl, add_comm]
          exact (hBA_iso_and_pair c).2
        · rw [ite_eq_right hsw]
          let b := weylPairSwap m a
          have hb_ne_sw_c : c ≠ weylPairSwap m b := by
            rw [weylPairSwap_involutive]; exact Ne.symm hac
          have hac_ab : A a * At c + A c * At a = 0 := by simpa [hsw] using hAB_pair a c
          have hcb_ab : A c * At b + A b * At c = 0 := by simpa [hb_ne_sw_c] using hAB_pair c b
          have hab_ab : A a * At b + A b * At a = 1 := by
            simpa [b, weylPairSwap_involutive] using hAB_pair a b
          have hu_iso : (A a + A c) * (At a + At c) = 0 := by
            rw [add_mul, mul_add, mul_add, hiso a, hiso c, zero_add, add_zero, hac_ab]
          have huv_1 : (A a + A c) * At b + A b * (At a + At c) = 1 := by
            have hrew : (A a + A c) * At b + A b * (At a + At c) =
                (A a * At b + A b * At a) + (A c * At b + A b * At c) := by
              rw [add_mul, mul_add]; ext i j; simp only [Matrix.add_apply]; ring
            rw [hrew, hab_ab, hcb_ab, add_zero]
          have hu_flip := (hflip_iso_pair (A a + A c) (At a + At c) (A b) (At b)
            hu_iso (hiso b) huv_1).1
          rw [add_mul, mul_add, mul_add, (hBA_iso_and_pair a).1, (hBA_iso_and_pair c).1,
            zero_add, add_zero] at hu_flip
          exact hu_flip
    let mkBlock (a : Fin (2 * m + 2)) :
        ((Fin dX → L) × (Fin dX → L)) →ₗ[L] ((Fin dX → L) × (Fin dX → L)) :=
      { toFun := fun uv => ((A a).mulVec uv.2, (At a).mulVec uv.1)
        map_add' := fun x y => by
          simp only [Prod.fst_add, Prod.snd_add, mulVec_add, Prod.mk_add_mk]
        map_smul' := fun c x => by
          simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, RingHom.id_apply, Prod.smul_mk] }
    have hmk_sq : ∀ a : Fin (2 * m + 2), mkBlock a ∘ₗ mkBlock a = 0 := fun a =>
      LinearMap.ext fun ⟨u, v⟩ => by
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, mkBlock, LinearMap.coe_mk,
          AddHom.coe_mk, mulVec_mulVec, A, At, e, hiso a, (hBA_iso_and_pair a).1, zero_mulVec,
          Prod.mk_zero_zero]
    have hmk_anti : ∀ a b : Fin (2 * m + 2),
        mkBlock a ∘ₗ mkBlock b + mkBlock b ∘ₗ mkBlock a =
          if a = weylPairSwap m b then LinearMap.id else 0 := fun a b => by
      by_cases hab : a = weylPairSwap m b
      · rw [ite_eq_left hab]
        have h1 := hAB_pair a b
        have h2' := hBA_anti_all a b
        rw [ite_eq_left hab] at h1 h2'
        ext ⟨u, v⟩ <;>
          simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, mkBlock,
            LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, mulVec_mulVec, ← add_mulVec, h1, h2',
            one_mulVec]
      · rw [ite_eq_right hab]
        have h1 := hAB_pair a b
        have h2' := hBA_anti_all a b
        rw [ite_eq_right hab] at h1 h2'
        ext ⟨u, v⟩ <;>
          simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, mkBlock,
            LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, mulVec_mulVec, ← add_mulVec, h1, h2',
            zero_mulVec, Prod.fst_zero, Prod.snd_zero]
    let idx₁ (r : Fin (m + 1)) : Fin (2 * m + 2) := ⟨2 * r.val, by omega⟩
    let idx₂ (r : Fin (m + 1)) : Fin (2 * m + 2) := ⟨2 * r.val + 1, by omega⟩
    have hsw₁₂ : ∀ r : Fin (m + 1), weylPairSwap m (idx₂ r) = idx₁ r := fun r => by
      ext; simp only [weylPairSwap, idx₁, idx₂, Nat.even_iff]
      split_ifs <;> omega
    have hdvdW := two_pow_dvd_finrank_of_hyperbolic_pairs (m + 1)
      (fun r => mkBlock (idx₁ r)) (fun r => mkBlock (idx₂ r))
      (fun r => hmk_sq (idx₁ r)) (fun r => hmk_sq (idx₂ r))
      (fun r => by rw [hmk_anti, hsw₁₂ r, ite_eq_left rfl])
      (fun r s hrs => by
        have hne : idx₁ r ≠ weylPairSwap m (idx₁ s) := by
          intro h; have hv := congrArg Fin.val h; dsimp [idx₁, weylPairSwap] at hv
          have hev : Even (2 * s.val) := ⟨s.val, by ring⟩
          simp only [hev, ↓reduceIte] at hv; omega
        rw [hmk_anti, ite_eq_right hne])
      (fun r s hrs => by
        have hne : idx₂ r ≠ weylPairSwap m (idx₂ s) := by
          rw [hsw₁₂ s]; intro h; have hv := congrArg Fin.val h; dsimp [idx₁, idx₂] at hv; omega
        rw [hmk_anti, ite_eq_right hne])
      (fun r s hrs => by
        have hne : idx₁ r ≠ weylPairSwap m (idx₂ s) := by
          rw [hsw₁₂ s]; exact fun h => hrs (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp [idx₁] at hv; omega))
        rw [hmk_anti, ite_eq_right hne])
    rw [Module.finrank_prod, Module.finrank_fin_fun L, ← two_mul, Nat.pow_succ,
      mul_comm (2 ^ m) 2] at hdvdW
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvdW
  · rintro ⟨q, hq⟩
    let S₀ := (weylSpinorPair m).1
    let St₀ := (weylSpinorPair m).2
    have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    let S_mat (a : Fin (2 * m + 2)) : Matrix (Fin dX) (Fin dX) L :=
      blockRepeat q hq hpow_pos ((S₀ a).map (Int.castRingHom L))
    let St_mat (a : Fin (2 * m + 2)) : Matrix (Fin dX) (Fin dX) L :=
      blockRepeat q hq hpow_pos ((St₀ a).map (Int.castRingHom L))
    let S_lin : (Fin (2 * m + 2) → L) →ₗ[L] Matrix (Fin dX) (Fin dX) L :=
      { toFun := fun y => ∑ a, y a • S_mat a
        map_add' := fun y₁ y₂ => by simp only [Pi.add_apply, add_smul, sum_add_distrib]
        map_smul' := fun c y => by
          simp only [Pi.smul_apply, smul_assoc, ← smul_sum, RingHom.id_apply] }
    let St_lin : (Fin (2 * m + 2) → L) →ₗ[L] Matrix (Fin dX) (Fin dX) L :=
      { toFun := fun y => ∑ a, y a • St_mat a
        map_add' := fun y₁ y₂ => by simp only [Pi.add_apply, add_smul, sum_add_distrib]
        map_smul' := fun c y => by
          simp only [Pi.smul_apply, smul_assoc, ← smul_sum, RingHom.id_apply] }
    have hsingle : ∀ a : Fin (2 * m + 2),
        S_lin (Pi.single a 1) = S_mat a ∧ St_lin (Pi.single a 1) = St_mat a := fun a => by
      constructor <;>
      · dsimp only [S_lin, St_lin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [sum_eq_single a]
        · simp
        · intro b _ hba; simp [Pi.single_eq_of_ne hba]
        · simp
    have hbasis_anti : ∀ a b : Fin (2 * m + 2),
        S_mat a * St_mat b + S_mat b * St_mat a =
          if a = weylPairSwap m b then 1 else 0 := fun a b => by
      dsimp only [S_mat, St_mat]
      rw [blockRepeat_mul, blockRepeat_mul, ← blockRepeat_add, ← Matrix.map_mul,
        ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), (weylSpinorPair_anticomm m a b).1]
      by_cases h : a = weylPairSwap m b
      · simp only [h, ↓reduceIte]
        have hmap1 : (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ).map (Int.castRingHom L) = 1 := by
          ext i j; simp [Matrix.one_apply]
        rw [hmap1, blockRepeat_one]
      · simp only [h, ↓reduceIte]
        have hmap0 : (0 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ).map (Int.castRingHom L) = 0 := by
          ext i j; simp
        rw [hmap0, blockRepeat_zero]
    refine ⟨S_lin, St_lin, fun a => ?_, fun y y' => ?_⟩
    · rw [(hsingle a).1, (hsingle a).2]
      dsimp only [S_mat, St_mat]
      rw [blockRepeat_mul, ← Matrix.map_mul, (weylSpinorPair_mul_self_zero m a).1]
      have hmap0 : (0 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ).map (Int.castRingHom L) = 0 := by
        ext i j; simp
      rw [hmap0, blockRepeat_zero]
    · dsimp only [S_lin, St_lin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [bilinear_sum_symm]
      calc (∑ a, ∑ b, (y a * y' b) • (S_mat a * St_mat b + S_mat b * St_mat a))
          = ∑ a, (y a * y' (weylPairSwap m a)) • (1 : Matrix (Fin dX) (Fin dX) L) :=
            sum_congr rfl fun a _ => by
              rw [sum_eq_single (weylPairSwap m a)]
              · rw [hbasis_anti, weylPairSwap_involutive, ite_eq_left rfl]
              · intro b _ hb
                have hne : a ≠ weylPairSwap m b := fun h => hb (by rw [h, weylPairSwap_involutive])
                rw [hbasis_anti, ite_eq_right hne, smul_zero]
              · simp
        _ = (∑ a, y a * y' (weylPairSwap m a)) • (1 : Matrix (Fin dX) (Fin dX) L) := by
            rw [← sum_smul]

end Cslib.Tensor

end
