/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Expander.MatrixDiscrepancy
import Mathlib.Tactic.FinCases

/-!
# Matrix discrepancy and biregular expander mixing tests

Concrete witnesses and boundary checks for `Cslib.MatrixDiscrepancy`:
1. Empty index domains and empty subsets.
2. Complete bipartite `K_{2,2}` (`centerMatrix = 0` and `‖centerMatrix‖ = 0`).
3. Disconnected `K_{2,2} ⊔ K_{2,2}` (`4 × 4`, exact `‖centerMatrix‖ = 2` and sharp equality
   `64 = 64` in `sq_sum_biregular_sub_le`).
4. Asymmetric `(2, 3)`-biregular edge-vertex incidence of `K_4` (`6 × 4`, `|L| ≠ |R|`, `c ≠ d`,
   verified `IsBiregular` via `decide`, exact `‖centerMatrix M‖ = √2`, and sharp equality
   `3/2 = 3/2` in `abs_card_interedges_biregular_sub_le`).
5. Unbalanced signed `4 × 4` matrix with non-constant row sums `[2, 0, 0, 0]`, certifying
   `3 / 2 ≤ ‖centerMatrix signedUnbal‖` from `abs_sum_centerMatrix_sub_le_l2_opNorm`.
6. Concrete `BipartiteRotationMap` bridge (`C_6`, `Fin 3 × Fin 3` with degree `2`), certifying
   exact `‖centerMatrix (biadjMatrix bipC6)‖ = 1` and `bipC6.nontrivialSingularValue = 1 / 2`.
7. Standard-axiom `#guard_msgs in #print axioms` audits for the headline theorems.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Combinatorics.Expander.MatrixDiscrepancy

open Cslib Cslib.MatrixDiscrepancy Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- 1. Empty index domains and empty subsets.
example (M : Matrix Empty (Fin 2) ℝ) :
    |∑ x ∈ (∅ : Finset Empty), ∑ y ∈ (univ : Finset (Fin 2)), M x y
        - ((∅ : Finset Empty).card : ℝ) / Fintype.card Empty * ∑ x, ∑ y ∈ univ, M x y
        - ((univ : Finset (Fin 2)).card : ℝ) / Fintype.card (Fin 2) * ∑ x ∈ ∅, ∑ y, M x y
        + ((∅ : Finset Empty).card : ℝ) * (univ : Finset (Fin 2)).card /
            (Fintype.card Empty * Fintype.card (Fin 2)) * ∑ x, ∑ y, M x y| ≤
      ‖centerMatrix M‖ * √(((∅ : Finset Empty).card : ℝ) * #(∅ : Finset Empty)ᶜ *
          (univ : Finset (Fin 2)).card * #(univ : Finset (Fin 2))ᶜ) /
        √(Fintype.card Empty * Fintype.card (Fin 2)) :=
  abs_sum_centerMatrix_sub_le_l2_opNorm M ∅ univ

-- 2. Complete bipartite K_{2,2}: every centered entry and the centered norm are zero.
private def k22 : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1

example : centerMatrix k22 = 0 ∧ ‖centerMatrix k22‖ = 0 := by
  have h : centerMatrix k22 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [centerMatrix_apply, k22, Fin.sum_univ_two]
  exact ⟨h, by rw [h, norm_zero]⟩

-- 3. Disconnected 2-regular K_{2,2} ⊔ K_{2,2}: sharp equality 2 = 2 (vs loose bound 4).
private def k22Disjoint : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if (i.val < 2) = (j.val < 2) then 1 else 0

private theorem k22Disjoint_row (i : Fin 4) : ∑ j, k22Disjoint i j = 2 := by
  fin_cases i <;> simp only [Fin.sum_univ_four, k22Disjoint, Matrix.of_apply] <;> norm_num

private theorem k22Disjoint_col (j : Fin 4) : ∑ i, k22Disjoint i j = 2 := by
  fin_cases j <;> simp only [Fin.sum_univ_four, k22Disjoint, Matrix.of_apply] <;> norm_num

private theorem k22Disjoint_norm_le : ‖centerMatrix k22Disjoint‖ ≤ 2 := by
  refine l2_opNorm_centerMatrix_le_of_bilinear k22Disjoint (by norm_num) fun u v _ _ => ?_
  have hs : ∑ x, ∑ y, u x * k22Disjoint x y * v y =
      (u 0 + u 1) * (v 0 + v 1) + (u 2 + u 3) * (v 2 + v 3) := by
    simp only [Fin.sum_univ_four, k22Disjoint, Matrix.of_apply]
    norm_num
    ring
  have h1 : (u 0 + u 1) ^ 2 ≤ 2 * (u 0 ^ 2 + u 1 ^ 2) := by nlinarith [sq_nonneg (u 0 - u 1)]
  have h2 : (u 2 + u 3) ^ 2 ≤ 2 * (u 2 ^ 2 + u 3 ^ 2) := by nlinarith [sq_nonneg (u 2 - u 3)]
  have h3 : (v 0 + v 1) ^ 2 ≤ 2 * (v 0 ^ 2 + v 1 ^ 2) := by nlinarith [sq_nonneg (v 0 - v 1)]
  have h4 : (v 2 + v 3) ^ 2 ≤ 2 * (v 2 ^ 2 + v 3 ^ 2) := by nlinarith [sq_nonneg (v 2 - v 3)]
  have hu2 : ∑ x, u x ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
    simp only [Fin.sum_univ_four]
  have hv2 : ∑ y, v y ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    simp only [Fin.sum_univ_four]
  rw [hs, hu2, hv2]
  refine le_of_sq_le_sq ?_ (by positivity)
  have hcs : ((u 0 + u 1) * (v 0 + v 1) + (u 2 + u 3) * (v 2 + v 3)) ^ 2 ≤
      ((u 0 + u 1) ^ 2 + (u 2 + u 3) ^ 2) * ((v 0 + v 1) ^ 2 + (v 2 + v 3) ^ 2) := by
    nlinarith [sq_nonneg ((u 0 + u 1) * (v 2 + v 3) - (u 2 + u 3) * (v 0 + v 1))]
  rw [mul_pow, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)]
  nlinarith

example :
    let U : Finset (Fin 4) := {0, 1}
    let W : Finset (Fin 4) := {0, 1}
    ‖centerMatrix k22Disjoint‖ = 2 ∧
      (∑ x ∈ U, ∑ y ∈ W, k22Disjoint x y - 2 * #U * #W / Fintype.card (Fin 4)) ^ 2 *
          (Fintype.card (Fin 4) * Fintype.card (Fin 4)) =
        ‖centerMatrix k22Disjoint‖ ^ 2 * ((#U : ℝ) * #Uᶜ * #W * #Wᶜ) ∧
      (∑ x ∈ U, ∑ y ∈ W, k22Disjoint x y - 2 * #U * #W / Fintype.card (Fin 4)) ^ 2 *
          (Fintype.card (Fin 4) * Fintype.card (Fin 4)) = 64 := by
  have hcardU : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hc : ({0, 1} : Finset (Fin 4))ᶜ.card = 2 := by decide
  have hlhs :
      (∑ x ∈ ({0, 1} : Finset (Fin 4)), ∑ y ∈ ({0, 1} : Finset (Fin 4)), k22Disjoint x y -
          2 * #({0, 1} : Finset (Fin 4)) * #({0, 1} : Finset (Fin 4)) / Fintype.card (Fin 4)) ^ 2 *
          (Fintype.card (Fin 4) * Fintype.card (Fin 4)) = 64 := by
    simp only [sum_pair (by decide : (0 : Fin 4) ≠ 1), k22Disjoint, Matrix.of_apply, hcardU,
      Fintype.card_fin]
    norm_num
  have h := sq_sum_biregular_sub_le k22Disjoint k22Disjoint_row k22Disjoint_col {0, 1} {0, 1}
  rw [hlhs, hcardU, hc] at h
  have hnorm_eq : ‖centerMatrix k22Disjoint‖ = 2 := by
    have hle := k22Disjoint_norm_le
    have hnn := norm_nonneg (centerMatrix k22Disjoint)
    norm_num at h
    nlinarith
  refine ⟨hnorm_eq, ?_, hlhs⟩
  rw [hlhs, hnorm_eq, hcardU, hc]
  norm_num

-- 4. Asymmetric (2, 3)-biregular K_4 incidence graph (6 edges on left, 4 vertices on right).
private def k4IncRel (e : Fin 6) (v : Fin 4) : Prop :=
  (e = 0 ∧ (v = 0 ∨ v = 1)) ∨
  (e = 1 ∧ (v = 0 ∨ v = 2)) ∨
  (e = 2 ∧ (v = 0 ∨ v = 3)) ∨
  (e = 3 ∧ (v = 1 ∨ v = 2)) ∨
  (e = 4 ∧ (v = 1 ∨ v = 3)) ∨
  (e = 5 ∧ (v = 2 ∨ v = 3))

private instance (e : Fin 6) (v : Fin 4) : Decidable (k4IncRel e v) :=
  inferInstanceAs (Decidable ((e = 0 ∧ (v = 0 ∨ v = 1)) ∨ _))

private theorem k4IncRel_biregular : Cslib.Bipartite.IsBiregular k4IncRel 2 3 := by
  constructor
  · intro e
    fin_cases e <;> decide
  · intro v
    fin_cases v <;> decide

private theorem k4IncRel_norm_le : ‖centerMatrix (bipartiteAdjMatrix k4IncRel)‖ ≤ √2 := by
  refine l2_opNorm_centerMatrix_le_of_bilinear (bipartiteAdjMatrix k4IncRel) (Real.sqrt_nonneg 2)
    fun u v _ hv => ?_
  have hvsum : v 0 + v 1 + v 2 + v 3 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hv
  have hMv : ∑ e : Fin 6, (∑ j : Fin 4, bipartiteAdjMatrix k4IncRel e j * v j) ^ 2 =
      2 * ∑ j : Fin 4, v j ^ 2 := by
    have h0 : ∑ j : Fin 4, bipartiteAdjMatrix k4IncRel 0 j * v j = v 0 + v 1 := by
      simp [Fin.sum_univ_four, bipartiteAdjMatrix_apply, k4IncRel]
    have h1 : ∑ j : Fin 4, bipartiteAdjMatrix k4IncRel 1 j * v j = v 0 + v 2 := by
      simp [Fin.sum_univ_four, bipartiteAdjMatrix_apply, k4IncRel]
    have h2 : ∑ j : Fin 4, bipartiteAdjMatrix k4IncRel 2 j * v j = v 0 + v 3 := by
      simp [Fin.sum_univ_four, bipartiteAdjMatrix_apply, k4IncRel]
    have h3 : ∑ j : Fin 4, bipartiteAdjMatrix k4IncRel 3 j * v j = v 1 + v 2 := by
      simp [Fin.sum_univ_four, bipartiteAdjMatrix_apply, k4IncRel]
    have h4 : ∑ j : Fin 4, bipartiteAdjMatrix k4IncRel 4 j * v j = v 1 + v 3 := by
      simp [Fin.sum_univ_four, bipartiteAdjMatrix_apply, k4IncRel]
    have h5 : ∑ j : Fin 4, bipartiteAdjMatrix k4IncRel 5 j * v j = v 2 + v 3 := by
      simp [Fin.sum_univ_four, bipartiteAdjMatrix_apply, k4IncRel]
    have h6 : ∑ e : Fin 6, (∑ j : Fin 4, bipartiteAdjMatrix k4IncRel e j * v j) ^ 2 =
        (v 0 + v 1) ^ 2 + (v 0 + v 2) ^ 2 + (v 0 + v 3) ^ 2 +
        (v 1 + v 2) ^ 2 + (v 1 + v 3) ^ 2 + (v 2 + v 3) ^ 2 := by
      rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
    rw [h6, Fin.sum_univ_four]
    linear_combination (v 0 + v 1 + v 2 + v 3) * hvsum
  have hbil : ∑ e : Fin 6, ∑ j : Fin 4, u e * bipartiteAdjMatrix k4IncRel e j * v j =
      ∑ e : Fin 6, u e * (∑ j : Fin 4, bipartiteAdjMatrix k4IncRel e j * v j) := by
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [hbil]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin 6)) u
    (fun e => ∑ j : Fin 4, bipartiteAdjMatrix k4IncRel e j * v j)
  rw [hMv, Real.sqrt_mul (by norm_num)] at hcs
  calc ∑ e : Fin 6, u e * ∑ j : Fin 4, bipartiteAdjMatrix k4IncRel e j * v j
      ≤ √(∑ e : Fin 6, u e ^ 2) * (√2 * √(∑ j : Fin 4, v j ^ 2)) := hcs
    _ = √2 * √(∑ e : Fin 6, u e ^ 2) * √(∑ j : Fin 4, v j ^ 2) := by ring

example :
    let U : Finset (Fin 6) := {0, 1, 2}
    let W : Finset (Fin 4) := {0}
    ‖centerMatrix (bipartiteAdjMatrix k4IncRel)‖ = √2 ∧
      |(#({p ∈ U ×ˢ W | k4IncRel p.1 p.2}) : ℝ) - 2 * #U * #W / Fintype.card (Fin 4)| = 3 / 2 ∧
      √2 * √((#U : ℝ) * #Uᶜ * #W * #Wᶜ) / √(Fintype.card (Fin 6) * Fintype.card (Fin 4)) =
        3 / 2 := by
  have hbound := abs_card_interedges_biregular_sub_le k4IncRel_biregular {0, 1, 2} {0}
  have hcard : #({p ∈ ({0, 1, 2} : Finset (Fin 6)) ×ˢ ({0} : Finset (Fin 4)) |
      k4IncRel p.1 p.2}) = 3 := by
    decide
  have hU : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
  have hUc : ({0, 1, 2} : Finset (Fin 6))ᶜ.card = 3 := by decide
  have hWc : ({0} : Finset (Fin 4))ᶜ.card = 3 := by decide
  have hlhs :
      |(#({p ∈ ({0, 1, 2} : Finset (Fin 6)) ×ˢ ({0} : Finset (Fin 4)) | k4IncRel p.1 p.2}) : ℝ) -
          2 * #({0, 1, 2} : Finset (Fin 6)) * #({0} : Finset (Fin 4)) / Fintype.card (Fin 4)| =
        3 / 2 := by
    rw [hcard, hU]
    norm_num
  set r : ℝ := √((#({0, 1, 2} : Finset (Fin 6)) : ℝ) * #({0, 1, 2} : Finset (Fin 6))ᶜ *
      #({0} : Finset (Fin 4)) * #({0} : Finset (Fin 4))ᶜ) /
    √(Fintype.card (Fin 6) * Fintype.card (Fin 4))
  have hr_sq : r ^ 2 = 9 / 8 := by
    dsimp only [r]
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hU, hUc, hWc,
      card_singleton, Fintype.card_fin]
    norm_num
  have hrhs : √2 * r = 3 / 2 := by
    have hsq : (√2 * r) ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hr_sq]
      norm_num
    have hnn : 0 ≤ √2 * r := by positivity
    nlinarith
  have hnorm_eq : ‖centerMatrix (bipartiteAdjMatrix k4IncRel)‖ = √2 := by
    push_cast at hbound
    rw [hlhs, mul_div_assoc] at hbound
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hbound 2
    rw [mul_pow, hr_sq] at hsq
    have hle := k4IncRel_norm_le
    have hnn := norm_nonneg (centerMatrix (bipartiteAdjMatrix k4IncRel))
    have hge : √2 ≤ ‖centerMatrix (bipartiteAdjMatrix k4IncRel)‖ := by
      refine le_of_sq_le_sq ?_ hnn
      rw [Real.sq_sqrt (by norm_num)]
      linarith
    exact le_antisymm hle hge
  refine ⟨hnorm_eq, hlhs, ?_⟩
  rw [mul_div_assoc]
  exact hrhs

-- 5. Unbalanced signed matrix (row sums [2, 0, 0, 0], non-constant): general centered EML holds.
private def signedUnbal : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 0;
     1, -1, 0, 0;
     0, 0, 1, -1;
     0, 0, -1, 1]

example :
    (∑ y, signedUnbal 0 y = 2 ∧ ∑ y, signedUnbal 1 y = 0) ∧
      (3 / 2 : ℝ) ≤ ‖centerMatrix signedUnbal‖ := by
  have hrows : ∑ y, signedUnbal 0 y = 2 ∧ ∑ y, signedUnbal 1 y = 0 := by
    simp only [Fin.sum_univ_four, signedUnbal, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  refine ⟨hrows, ?_⟩
  have h := abs_sum_centerMatrix_sub_le_l2_opNorm signedUnbal {2} {2}
  have hc : ({2} : Finset (Fin 4))ᶜ.card = 3 := by decide
  have hlhs :
      |∑ x ∈ ({2} : Finset (Fin 4)), ∑ y ∈ ({2} : Finset (Fin 4)), signedUnbal x y
          - (#({2} : Finset (Fin 4)) : ℝ) / Fintype.card (Fin 4) *
              ∑ x, ∑ y ∈ ({2} : Finset (Fin 4)), signedUnbal x y
          - (#({2} : Finset (Fin 4)) : ℝ) / Fintype.card (Fin 4) *
              ∑ x ∈ ({2} : Finset (Fin 4)), ∑ y, signedUnbal x y
          + (#({2} : Finset (Fin 4)) : ℝ) * #({2} : Finset (Fin 4)) /
              (Fintype.card (Fin 4) * Fintype.card (Fin 4)) *
              ∑ x, ∑ y, signedUnbal x y| = 9 / 8 := by
    simp only [sum_singleton, card_singleton, Fintype.card_fin, Fin.sum_univ_four,
      signedUnbal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rw [hlhs, hc, card_singleton, Fintype.card_fin] at h
  have hsqrt9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt16 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num at h
  rw [hsqrt9, hsqrt16] at h
  linarith

-- 6. Concrete BipartiteRotationMap bridge (2-regular C_6 on Fin 3 × Fin 3):
-- exact ‖centerMatrix (biadjMatrix bipC6)‖ = 1 and σ₂(bipC6) = 1 / 2.
private def bipC6 : BipartiteRotationMap (Fin 3) (Fin 3) (Fin 2) where
  toRight :=
    { toFun := fun p => if p.2 = 0 then (p.1 + 1, 0) else (p.1 + 2, 1)
      invFun := fun q => if q.2 = 0 then (q.1 + 2, 0) else (q.1 + 1, 1)
      left_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl
      right_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl }

private theorem biadjMatrix_bipC6_apply (u v : Fin 3) :
    biadjMatrix bipC6 u v = if u = v then 0 else 1 := by
  fin_cases u <;> fin_cases v <;>
    simp only [biadjMatrix_apply, bipC6, BipartiteRotationMap.neighborRight, Equiv.coe_fn_mk] <;>
    (try simp only [↓reduceIte]) <;>
    (try rw [ite_eq_right (by decide)]) <;>
    exact_mod_cast (by decide : #{i : Fin 2 | _} = _)

example :
    ‖centerMatrix (biadjMatrix bipC6)‖ = 1 ∧ bipC6.nontrivialSingularValue = 1 / 2 := by
  have hle : ‖centerMatrix (biadjMatrix bipC6)‖ ≤ 1 := by
    refine l2_opNorm_centerMatrix_le_of_bilinear (biadjMatrix bipC6) zero_le_one
      fun u v hu _ => ?_
    have husum : u 0 + u 1 + u 2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hu
    have hbil : ∑ x, ∑ y, u x * biadjMatrix bipC6 x y * v y = ∑ x, (-u x) * v x := by
      simp only [Fin.sum_univ_three, biadjMatrix_bipC6_apply]
      norm_num
      linear_combination (v 0 + v 1 + v 2) * husum
    rw [hbil, one_mul]
    simpa only [neg_sq] using Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin 3))
      (fun x => -u x) v
  have hge : 1 ≤ ‖centerMatrix (biadjMatrix bipC6)‖ := by
    let f : Fin 3 → ℝ := ![1, -1, 0]
    have hf0 : ∑ x, f x = 0 := by simp [f, Fin.sum_univ_three]
    have h := abs_sum_centerMatrix_mul_le_l2_opNorm (biadjMatrix bipC6) f f
    rw [sum_mul_centerMatrix_mul_of_sum_eq_zero _ hf0 hf0] at h
    have hlhs : |∑ x, ∑ y, f x * biadjMatrix bipC6 x y * f y| = 2 := by
      simp only [Fin.sum_univ_three, biadjMatrix_bipC6_apply, f, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hnormf : ∑ x, (f x - (∑ x', f x') / Fintype.card (Fin 3)) ^ 2 = 2 := by
      simp only [hf0, zero_div, sub_zero, Fin.sum_univ_three, f, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    rw [hlhs, hnormf, mul_assoc, Real.mul_self_sqrt (by norm_num)] at h
    linarith
  have hnorm : ‖centerMatrix (biadjMatrix bipC6)‖ = 1 := le_antisymm hle hge
  have hbridge := l2_opNorm_centerMatrix_biadjMatrix bipC6
  rw [hnorm, Fintype.card_fin] at hbridge
  exact ⟨hnorm, by norm_num at hbridge; linarith⟩

/-! ### 7. Standard-axiom `#guard_msgs` audits for headline theorems -/

/--
info: 'Cslib.MatrixDiscrepancy.l2_opNorm_centerMatrix_le_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.MatrixDiscrepancy.l2_opNorm_centerMatrix_le_iff

/--
info: 'Cslib.MatrixDiscrepancy.abs_sum_centerMatrix_mul_le_l2_opNorm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.MatrixDiscrepancy.abs_sum_centerMatrix_mul_le_l2_opNorm

/--
info: 'Cslib.MatrixDiscrepancy.abs_sum_centerMatrix_mul_le_of_bilinear'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.MatrixDiscrepancy.abs_sum_centerMatrix_mul_le_of_bilinear

/--
info: 'Cslib.MatrixDiscrepancy.abs_sum_centerMatrix_sub_le_l2_opNorm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.MatrixDiscrepancy.abs_sum_centerMatrix_sub_le_l2_opNorm

/--
info: 'Cslib.MatrixDiscrepancy.abs_sum_biregular_sub_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.MatrixDiscrepancy.abs_sum_biregular_sub_le

/--
info: 'Cslib.MatrixDiscrepancy.sq_sum_biregular_sub_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.MatrixDiscrepancy.sq_sum_biregular_sub_le

/--
info: 'Cslib.MatrixDiscrepancy.abs_card_interedges_biregular_sub_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.MatrixDiscrepancy.abs_card_interedges_biregular_sub_le

/--
info: 'Cslib.MatrixDiscrepancy.l2_opNorm_centerMatrix_biadjMatrix'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.MatrixDiscrepancy.l2_opNorm_centerMatrix_biadjMatrix

end CslibFrontierTests.Foundations.Combinatorics.Expander.MatrixDiscrepancy
