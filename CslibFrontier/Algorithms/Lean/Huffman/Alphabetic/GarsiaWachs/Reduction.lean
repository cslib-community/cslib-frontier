/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.Basic
public import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.GarsiaWachs.TreeSurgery
import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.GarsiaWachs.LevelCut
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Garsia–Wachs Critical-Pair Reduction (Theorems A and B)

This module proves the algebraic reduction theorems of [GarsiaWachs1977] and [Kingston1988] for a
critical-pair split `W = A ++ B ++ [x, y] ++ C` and its reduced sequence
`W' = A ++ [x + y] ++ B ++ C` (bundled in `GWSplit β`):

1. **Theorem A (`exists_reduced_add_le`)**: every optimal alphabetic tree `T₀` on `W` yields an
   alphabetic tree `T'` on `W'` satisfying `T'.weightedPathLength id + (x + y) ≤ T₀.wpl`. The
   proof equalizes the depths of `x` and `y` (Step A0), bounds all depths in `B` from below
   (Claim A1), and cuts at depth `d'` into Right-Type 1 (`reduce_rightType1`) and Right-Type 2
   (`reduce_rightType2`) surgeries.
2. **Theorem B (`exists_lift_of_optimal`)**: every optimal alphabetic tree `T'` on `W'` lifts back
   to an alphabetic tree `T` on `W` preserving the depth blocks of `A`, `B`, `C`, placing `x` and
   `y` at depth `dz + 1`, and achieving exact cost `T'.weightedPathLength id + (x + y)`
   (`LiftSpec`). The proof bounds all depths in `B` by `dz ≤ d_p ≤ dz + 1` (Parts B1 and B2) and
   replaces the uniform-depth slice starting at `x + y` (Part B3, handling both exact fit and a
   straddling final block via `lift_straddling_block`).

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.GWSplit`: bundled critical-pair split
  `W = A ++ B ++ [x, y] ++ C` and `W' = A ++ [x + y] ++ B ++ C` with its Phase 1 invariants.
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.LiftSpec`: `Prop`-valued specification of lifting an
  optimal tree on `s.W'` back to `s.W` with preserved outer depth blocks and exact cost shift.

## Main results

* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.exists_reduced_add_le`: Theorem A
  (`opt(W') + (x + y) ≤ opt(W)`).
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.exists_lift_of_optimal`: Theorem B (exact lifting
  with depth-block preservation).

## Implementation notes

The 2-decreasing prefix inequalities, splice index accessors, Claim A1, Parts B1–B2, and the
per-case surgery lemmas (`reduce_rightType1`, `reduce_rightType2`, `lift_straddling_block`) stay
private to this module so the exported surface consists solely of `GWSplit`, `LiftSpec`,
`exists_reduced_add_le`, and `exists_lift_of_optimal`.

## References

* [GarsiaWachs1977] Adriano M. Garsia and Michelle L. Wachs, *A New Algorithm for Minimum Cost
  Binary Trees*, SIAM Journal on Computing 6(4), pp. 622–642, 1977.
* [Kingston1988] Jeffrey H. Kingston, *A New Proof of the Garsia–Wachs Algorithm*, Journal of
  Algorithms 9(1), pp. 129–136, 1988.
-/

public section

namespace Cslib.Algorithms.Lean.Huffman.GarsiaWachs

/-! ## Strictly 2-decreasing prefix inequalities and splice accessors -/

/-- In a strictly 2-decreasing list `P` ending in `[x, y]`, every index `i < P.length - 2` is
strictly greater than the terminal element of the same parity (`x` or `y`). -/
private theorem twoDec_gt_tail {β : Type*} [Preorder β] {P : List β}
    (h2dec : ∀ i (hi : i + 2 < P.length), P[i + 2]'hi < P[i]'(by omega))
    {i : ℕ} (hi : i + 2 < P.length) :
    ((P.length - 1 - i) % 2 = 0 → P[P.length - 1]'(by omega) < P[i]'(by omega)) ∧
    ((P.length - 1 - i) % 2 = 1 → P[P.length - 2]'(by omega) < P[i]'(by omega)) := by
  induction hn : P.length - 1 - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    constructor
    · intro hpar
      by_cases h2 : i + 2 = P.length - 1
      · convert h2dec i hi using 2
        exact h2.symm
      · exact ((ih (P.length - 1 - (i + 2)) (by omega) (by omega) rfl).1 (by omega)).trans
          (h2dec i hi)
    · intro hpar
      by_cases h2 : i + 2 = P.length - 2
      · convert h2dec i hi using 2
        exact h2.symm
      · exact ((ih (P.length - 1 - (i + 2)) (by omega) (by omega) rfl).2 (by omega)).trans
          (h2dec i hi)

/-- In a strictly 2-decreasing list `P = Q ++ [x, y]`, any adjacent pair `(P[i], P[i + 1])` with
`i + 1 < Q.length` has sum strictly greater than `x + y`. -/
private theorem twoDec_adj_sum_gt {β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedCancelAddMonoid β] {Q : List β} {x y : β}
    (h2dec : ∀ i (hi : i + 2 < (Q ++ [x, y]).length),
      (Q ++ [x, y])[i + 2]'hi < (Q ++ [x, y])[i]'(by omega))
    {i : ℕ} (hi : i + 1 < Q.length) :
    x + y < Q[i]'(by omega) + Q[i + 1]'hi := by
  set P := Q ++ [x, y]
  have hPlen : P.length = Q.length + 2 := by simp [P]
  have hP_x : P[P.length - 2]'(by omega) = x := by
    simp only [P, hPlen, List.getElem_append_right (by omega : Q.length ≤ Q.length + 2 - 2)]
    simp
  have hP_y : P[P.length - 1]'(by omega) = y := by
    simp only [P, hPlen, List.getElem_append_right (by omega : Q.length ≤ Q.length + 2 - 1)]
    simp
  have hPi : P[i]'(by omega) = Q[i]'(by omega) := List.getElem_append_left (by omega)
  have hPi1 : P[i + 1]'(by omega) = Q[i + 1]'hi := List.getElem_append_left hi
  have h1 := twoDec_gt_tail (P := P) h2dec (i := i) (by omega)
  have h2 := twoDec_gt_tail (P := P) h2dec (i := i + 1) (by omega)
  by_cases hpar : (P.length - 1 - i) % 2 = 0
  · have hy_lt : y < Q[i]'(by omega) := by simpa only [hP_y, hPi] using h1.1 hpar
    have hx_lt : x < Q[i + 1]'hi := by simpa only [hP_x, hPi1] using h2.2 (by omega)
    simpa only [add_comm x y] using add_lt_add hy_lt hx_lt
  · have hx_lt : x < Q[i]'(by omega) := by simpa only [hP_x, hPi] using h1.2 (by omega)
    have hy_lt : y < Q[i + 1]'hi := by simpa only [hP_y, hPi1] using h2.1 (by omega)
    exact add_lt_add hx_lt hy_lt

section SpliceAccessors

variable {α : Type*} {A B C : List α} {x y z : α}

private theorem getElem_splice2_B {i : ℕ}
    (hlo : A.length ≤ i) (hhi : i < A.length + B.length)
    (hi : i < (A ++ B ++ [x, y] ++ C).length := by simp; omega) :
    (A ++ B ++ [x, y] ++ C)[i]'hi = B[i - A.length]'(by omega) := by
  simp only [List.append_assoc]
  rw [List.getElem_append_right hlo, List.getElem_append_left (by omega)]

private theorem getElem_splice2_x
    (hi : A.length + B.length < (A ++ B ++ [x, y] ++ C).length := by simp; omega) :
    (A ++ B ++ [x, y] ++ C)[A.length + B.length]'hi = x := by
  simp only [List.append_assoc (A ++ B)]
  rw [List.getElem_append_right (by simp)]
  simp

private theorem getElem_splice2_y
    (hi : A.length + B.length + 1 < (A ++ B ++ [x, y] ++ C).length := by simp; omega) :
    (A ++ B ++ [x, y] ++ C)[A.length + B.length + 1]'hi = y := by
  simp only [List.append_assoc (A ++ B)]
  rw [List.getElem_append_right (by simp)]
  simp

private theorem getElem_splice2_C {i : ℕ}
    (hlo : A.length + B.length + 2 ≤ i)
    (hhi : i - (A.length + B.length + 2) < C.length)
    (hi : i < (A ++ B ++ [x, y] ++ C).length := by simp; omega) :
    (A ++ B ++ [x, y] ++ C)[i]'hi = C[i - (A.length + B.length + 2)]'hhi := by
  rw [List.getElem_append_right (by simp; omega)]
  congr 1
  simp
  omega

private theorem getElem_splice1_A {i : ℕ}
    (h : i < A.length) (hi : i < (A ++ [z] ++ B ++ C).length := by simp; omega) :
    (A ++ [z] ++ B ++ C)[i]'hi = A[i]'h := by
  simp only [List.append_assoc, List.getElem_append_left h]

private theorem getElem_splice1_z
    (hi : A.length < (A ++ [z] ++ B ++ C).length := by simp; omega) :
    (A ++ [z] ++ B ++ C)[A.length]'hi = z := by
  simp only [List.append_assoc]
  rw [List.getElem_append_right le_rfl]
  simp

private theorem getElem_splice1_B {i : ℕ}
    (hlo : A.length < i) (hhi : i ≤ A.length + B.length)
    (hi : i < (A ++ [z] ++ B ++ C).length := by simp; omega) :
    (A ++ [z] ++ B ++ C)[i]'hi = B[i - (A.length + 1)]'(by omega) := by
  simp only [List.append_assoc (A ++ [z])]
  rw [List.getElem_append_right (by simp; omega),
    List.getElem_append_left (by simp; omega)]
  congr 1
  simp

private theorem getElem_splice1_C {i : ℕ}
    (hlo : A.length + 1 + B.length ≤ i)
    (hhi : i - (A.length + 1 + B.length) < C.length)
    (hi : i < (A ++ [z] ++ B ++ C).length := by simp; omega) :
    (A ++ [z] ++ B ++ C)[i]'hi = C[i - (A.length + 1 + B.length)]'hhi := by
  rw [List.getElem_append_right (by simp; omega)]
  congr 1
  simp
  omega

end SpliceAccessors

/-! ## `GWSplit` context and invariants -/

/-- Bundled Garsia–Wachs critical-pair split `W = A ++ B ++ [x, y] ++ C` and
`W' = A ++ [x + y] ++ B ++ C` together with the Phase 1 invariants. -/
structure GWSplit (β : Type*) [AddCommMonoid β] [LinearOrder β] where
  /-- Prefix left of the reinsertion point. -/
  A : List β
  /-- Skipped elements strictly lighter than `x + y`. -/
  B : List β
  /-- Suffix right of the combined adjacent pair `(x, y)`. -/
  C : List β
  /-- Left weight of the combined adjacent pair. -/
  x : β
  /-- Right weight of the combined adjacent pair. -/
  y : β
  /-- Every weight in `W` is nonnegative. -/
  hnn : ∀ a ∈ A ++ B ++ [x, y] ++ C, 0 ≤ a
  /-- The prefix `A ++ B ++ [x, y]` is strictly 2-decreasing. -/
  h2dec : ∀ i (hi : i + 2 < (A ++ B ++ [x, y]).length),
    (A ++ B ++ [x, y])[i + 2]'hi < (A ++ B ++ [x, y])[i]'(by omega)
  /-- If `C` is nonempty, `x` is no heavier than its head. -/
  hC : ∀ c cs, C = c :: cs → x ≤ c
  /-- If `A` is nonempty, its last element is at least `x + y`. -/
  hA : ∀ ha : A ≠ [], x + y ≤ A.getLast ha
  /-- Every skipped element in `B` is strictly lighter than `x + y`. -/
  hB : ∀ b ∈ B, b < x + y

section GWSplitBasic

variable {β : Type*} [AddCommMonoid β] [LinearOrder β]

/-- Original weight sequence `A ++ B ++ [x, y] ++ C`. -/
abbrev GWSplit.W (s : GWSplit β) : List β :=
  s.A ++ s.B ++ [s.x, s.y] ++ s.C

/-- Reduced weight sequence `A ++ [x + y] ++ B ++ C`. -/
abbrev GWSplit.W' (s : GWSplit β) : List β :=
  s.A ++ [s.x + s.y] ++ s.B ++ s.C

/-- Combined weight `x + y`. -/
abbrev GWSplit.z (s : GWSplit β) : β :=
  s.x + s.y

private theorem GWSplit.length_W (s : GWSplit β) :
    s.W.length = s.A.length + s.B.length + 2 + s.C.length := by
  simp
  omega

private theorem GWSplit.length_W' (s : GWSplit β) :
    s.W'.length = s.A.length + 1 + s.B.length + s.C.length := by
  simp
  omega

/-- Nonnegativity of all weights in the reduced sequence `s.W'`. -/
theorem GWSplit.hnn' [IsOrderedAddMonoid β] (s : GWSplit β) : ∀ a ∈ s.W', 0 ≤ a := by
  intro a ha
  simp only [List.mem_append, List.mem_singleton] at ha
  rcases ha with ((ha | rfl) | ha) | ha
  · exact s.hnn a (by simp [ha])
  · exact add_nonneg (s.hnn s.x (by simp)) (s.hnn s.y (by simp))
  · exact s.hnn a (by simp [ha])
  · exact s.hnn a (by simp [ha])

private theorem GWSplit.W_getElem_k (s : GWSplit β)
    (hi : s.A.length + s.B.length < s.W.length := by rw [s.length_W]; omega) :
    s.W[s.A.length + s.B.length]'hi = s.x :=
  getElem_splice2_x hi

private theorem GWSplit.W_getElem_k1 (s : GWSplit β)
    (hi : s.A.length + s.B.length + 1 < s.W.length := by rw [s.length_W]; omega) :
    s.W[s.A.length + s.B.length + 1]'hi = s.y :=
  getElem_splice2_y hi

private theorem GWSplit.W'_getElem?_a (s : GWSplit β) : s.W'[s.A.length]? = some s.z := by
  rw [List.getElem?_eq_getElem (by rw [s.length_W']; omega)]
  exact congrArg some (getElem_splice1_z _)

private theorem GWSplit.W_lt_z_of_B (s : GWSplit β)
    {p : ℕ} (hlo : s.A.length ≤ p) (hhi : p < s.A.length + s.B.length)
    (hp : p < s.W.length := by rw [s.length_W]; omega) : s.W[p]'hp < s.z := by
  rw [getElem_splice2_B hlo hhi hp]
  exact s.hB _ (List.getElem_mem _)

private theorem GWSplit.W'_lt_z_of_B (s : GWSplit β)
    {p : ℕ} (hlo : s.A.length < p) (hhi : p ≤ s.A.length + s.B.length)
    (hp : p < s.W'.length := by rw [s.length_W']; omega) : s.W'[p]'hp < s.z := by
  rw [getElem_splice1_B hlo hhi hp]
  exact s.hB _ (List.getElem_mem _)

private theorem GWSplit.W_k_le_k2 (s : GWSplit β)
    (h2 : s.A.length + s.B.length + 2 < s.W.length) :
    s.W[s.A.length + s.B.length]'(by omega) ≤ s.W[s.A.length + s.B.length + 2]'h2 := by
  have hC_ne : s.C ≠ [] := List.ne_nil_of_length_pos (by have := s.length_W; omega)
  rcases List.exists_cons_of_ne_nil hC_ne with ⟨c, cs, hC_eq⟩
  rw [s.W_getElem_k, getElem_splice2_C le_rfl (by rw [s.length_W] at h2; omega) h2]
  simpa [hC_eq] using s.hC c cs hC_eq

private theorem GWSplit.y_lt_W_prev (s : GWSplit β)
    (h1 : 0 < s.A.length + s.B.length)
    (hp : s.A.length + s.B.length - 1 < s.W.length := by rw [s.length_W]; omega) :
    s.y < s.W[s.A.length + s.B.length - 1]'hp := by
  have hdec := s.h2dec (s.A.length + s.B.length - 1) (by simp; omega)
  have hsub1 : s.A.length + s.B.length - 1 + 2 - (s.A.length + s.B.length) = 1 := by omega
  have hP1 : (s.A ++ s.B ++ [s.x, s.y])[s.A.length + s.B.length - 1 + 2]'(by simp; omega) =
      s.y := by
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, hsub1, List.getElem_cons_succ, List.getElem_cons_zero]
  have hP0 : (s.A ++ s.B ++ [s.x, s.y])[s.A.length + s.B.length - 1]'(by simp; omega) =
      s.W[s.A.length + s.B.length - 1]'hp :=
    (List.getElem_append_left (by simp; omega)).symm
  rwa [hP1, hP0] at hdec

private theorem GWSplit.W'_adj_sum_gt [IsOrderedCancelAddMonoid β] (s : GWSplit β)
    {q : ℕ} (hq : q + 1 < s.W'.length) (hlo : s.A.length + 1 ≤ q)
    (hhi : q ≤ s.A.length + s.B.length) :
    s.z < s.W'[q]'(by omega) + s.W'[q + 1]'hq := by
  have hW'_len := s.length_W'
  by_cases hlt : q < s.A.length + s.B.length
  · have hj : (s.A.length + (q - (s.A.length + 1))) + 1 < (s.A ++ s.B).length := by
      simp
      omega
    have hsum :=
      twoDec_adj_sum_gt (Q := s.A ++ s.B) (by simpa [List.append_assoc] using s.h2dec) hj
    have h0 : s.W'[q]'(by omega) =
        (s.A ++ s.B)[s.A.length + (q - (s.A.length + 1))]'(by omega) := by
      rw [getElem_splice1_B (by omega) hhi, List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
    have h1 : s.W'[q + 1]'hq = (s.A ++ s.B)[s.A.length + (q - (s.A.length + 1)) + 1]'hj := by
      rw [getElem_splice1_B (by omega) (by omega), List.getElem_append_right (by omega)]
      congr 1
      omega
    rwa [h0, h1]
  · have hq_eq : q = s.A.length + s.B.length := by omega
    have hC_ne : s.C ≠ [] := List.ne_nil_of_length_pos (by omega)
    rcases List.exists_cons_of_ne_nil hC_ne with ⟨c, cs, hC_eq⟩
    have hWq : s.W'[q]'(by omega) =
        s.W[s.A.length + s.B.length - 1]'(by rw [s.length_W]; omega) := by
      rw [getElem_splice1_B (by omega) hhi, getElem_splice2_B (by omega) (by omega)]
      congr 1
      omega
    have hsub0 : q + 1 - (s.A.length + 1 + s.B.length) = 0 := by omega
    have hWq1 : s.W'[q + 1]'hq = c := by
      rw [getElem_splice1_C (by omega) (by omega) hq]
      simp [hC_eq, hsub0]
    rw [hWq, hWq1]
    have hy_lt : s.y < s.W[s.A.length + s.B.length - 1]'(by rw [s.length_W]; omega) :=
      s.y_lt_W_prev (by omega)
    simpa only [add_comm s.x s.y] using add_lt_add_of_lt_of_le hy_lt (s.hC c cs hC_eq)

end GWSplitBasic

/-! ## Claim A1 and Theorem A (`opt(W') + (x + y) ≤ opt(W)`) -/

section TheoremA

variable {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]

/-- **Claim A1**: in an optimal alphabetic tree `T` on `W = A ++ B ++ [x, y] ++ C` where `x` and
`y` have depth `d' + 1`, every leaf in `B` has depth `≥ d'`. -/
private theorem depth_ge_of_optimal_W
    (s : GWSplit β) {T : CodeTree β} {d' : ℕ}
    (hopt : IsAlphabeticOptimal id s.W T)
    (hdk : (depths T)[s.A.length + s.B.length]? = some (d' + 1)) :
    ∀ p (hp : p < (depths T).length),
      s.A.length ≤ p → p < s.A.length + s.B.length → d' ≤ (depths T)[p]'hp := by
  set k := s.A.length + s.B.length
  have hW_len := s.length_W
  have hT_dlen : (depths T).length = s.W.length := by rw [length_depths, hopt.1]
  by_contra hnot
  push Not at hnot
  obtain ⟨p₀, hp₀, hp₀_lo, hp₀_hi, hp₀_lt⟩ := hnot
  obtain ⟨p, hp_lo, hp_hi, ⟨hp_lt, hd_lt⟩, hge_after⟩ :=
    Nat.exists_greatest_between
      (P := fun q => ∃ hq : q < (depths T).length, (depths T)[q]'hq < d')
      (Nat.le_sub_one_of_lt hp₀_hi) ⟨hp₀, hp₀_lt⟩
  set d := (depths T)[p]'hp_lt
  have hdk_eq : (depths T)[k]'(by omega) = d' + 1 := by
    rw [List.getElem?_eq_getElem (by omega)] at hdk
    exact Option.some.inj hdk
  refine contradiction_of_deep_after_shallow hopt (show p < k by omega) (by omega) rfl (by omega)
    (fun q hq hlo hhi => ?_) fun qv hqv hqv_lo hqv_hi _ S pos hget _ hpos_le hk_lt h2S => ?_
  · rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact le_rfl
    · rcases eq_or_lt_of_le hhi with rfl | hlt
      · omega
      · exact le_of_lt (lt_of_lt_of_le hd_lt
          (Nat.le_of_not_lt fun h => hge_after q hgt (Nat.le_sub_one_of_lt hlt) ⟨hq, h⟩))
  · have hWqv_lt : s.W[qv]'hqv < s.z := s.W_lt_z_of_B (by omega) hqv_hi hqv
    rcases adj_sum_le_weight_of_covers s.hnn hget hpos_le hk_lt h2S with ⟨_, hle⟩ | ⟨_, _, hle⟩
    · rw [s.W_getElem_k, s.W_getElem_k1] at hle
      exact lt_of_lt_of_le hWqv_lt hle
    · rw [s.W_getElem_k] at hle
      have hxy : s.z < s.W[k - 1]'(by omega) + s.x := by
        simpa only [add_comm s.x s.y] using add_lt_add_left (s.y_lt_W_prev (by omega)) s.x
      exact (hWqv_lt.trans hxy).trans_le hle

/-- **Right-Type 1 surgery** for Theorem A: when both `k` and `k + 1` lie inside the last uniform
slice block `u_last`, we have `u_last = .branch (.leaf s.x) (.leaf s.y)` and `Y_C = []`, so
inserting `s.z` after `X` into `U.dropLast` produces the reduced forest `V`. -/
private theorem reduce_rightType1 (s : GWSplit β) {T : CodeTree β} {d' : ℕ}
    {ldP ldQ : List (CodeTree β × ℕ)} {U : List (CodeTree β)} {X Y_C : List β}
    (hs : UniformSliceRange d' T s.A.length (s.A.length + s.B.length + 1) ldP ldQ U)
    (hX_len : X.length = s.A.length - (flatLeaves ldP).length)
    (hYC_len : Y_C.length = (flatLeaves ldP).length + (forestLeaves U).length -
      (s.A.length + s.B.length + 2))
    (hU_flat : forestLeaves U = X ++ s.B ++ [s.x, s.y] ++ Y_C)
    (hXB_nn : ∀ a ∈ X ++ s.B, 0 ≤ a)
    (hz_X : ∀ hX : X ≠ [], s.z ≤ X.getLast hX)
    (hdk : (depths T)[s.A.length + s.B.length]? = some (d' + 1))
    (hdk1 : (depths T)[s.A.length + s.B.length + 1]? = some (d' + 1))
    (hWk : T.leaves[s.A.length + s.B.length]? = some s.x)
    (hWk1 : T.leaves[s.A.length + s.B.length + 1]? = some s.y)
    (hRT1 : (flatLeaves (ldP ++ U.dropLast.map (·, d'))).length ≤ s.A.length + s.B.length) :
    ∃ V : List (CodeTree β),
      V.length = U.length ∧
      forestLeaves V = X ++ [s.z] ++ s.B ++ Y_C ∧
      forestWpl V + s.z ≤ forestWpl U := by
  set k := s.A.length + s.B.length
  set sP := (flatLeaves ldP).length
  set U_init := U.dropLast
  set u_last := U.getLast hs.nonempty
  have hU_split : U = U_init ++ [u_last] := (List.dropLast_append_getLast hs.nonempty).symm
  set s_last := (flatLeaves (ldP ++ U_init.map (·, d'))).length
  have hs_last_eq : s_last = sP + (forestLeaves U_init).length := by simp [s_last, sP]
  have hsplit_last : (cutAtDepth d' T).leafDepths =
      (ldP ++ U_init.map (·, d')) ++ (u_last, d') :: ldQ := by
    rw [hs.leafDepths_eq, hU_split]
    simp [List.append_assoc]
  have hk1_rel : k + 1 - s_last < u_last.leaves.length := by
    have hlen_U :
      (forestLeaves U).length = (forestLeaves U_init).length + u_last.leaves.length := by
      rw [hU_split]
      simp
    have hhi₂ := hs.hi_lt_end
    omega
  obtain ⟨hdk1_rel, hlk1_opt⟩ := cutAtDepth_rel_depth_one hsplit_last hk1_rel (by omega) hdk1
  have hlk1 : u_last.leaves[k + 1 - s_last]'hk1_rel = s.y :=
    Option.some.inj (hlk1_opt.symm.trans hWk1)
  obtain ⟨hdk_rel, hlk_opt⟩ :=
    cutAtDepth_rel_depth_one hsplit_last (j := k - s_last) (by omega) (by omega) hdk
  have hsub_succ : k - s_last + 1 = k + 1 - s_last := by omega
  obtain ⟨_, hu_last_eq⟩ := eq_branch_leaf_leaf_of_adj_depth_one (j := k - s_last) (by omega)
    hdk_rel (by simpa only [hsub_succ] using hdk1_rel)
  have hu_xy : u_last = .branch (.leaf s.x) (.leaf s.y) := by
    have hly_idx : u_last.leaves[k - s_last + 1]'(by omega) = s.y := by
      simpa only [hsub_succ] using hlk1
    rw [Option.some.inj (hlk_opt.symm.trans hWk), hly_idx] at hu_last_eq
    exact hu_last_eq
  have hYC_nil : Y_C = [] := by
    have hlen_U : (forestLeaves U).length = k + 2 - sP := by
      rw [hU_split, hu_xy]
      simp only [forestLeaves_append, forestLeaves_cons, forestLeaves_nil, CodeTree.leaves_branch,
        CodeTree.leaves_leaf, List.length_append, List.length_singleton, List.length_nil]
      omega
    exact List.length_eq_zero_iff.mp (by omega)
  have hUinit_flat : forestLeaves U_init = X ++ s.B :=
    List.append_cancel_right (bs := [s.x, s.y]) <| by
      rw [hU_split, hu_xy, hYC_nil] at hU_flat
      simpa [List.append_assoc] using hU_flat
  obtain ⟨V, hV_len, hV_flat, hV_wpl, _⟩ := insertAfterPrefix_le hUinit_flat hXB_nn hz_X
    fun u₀ Ms hEq _ => by
      have hhead : U.head hs.nonempty = u₀ := by simp [hU_split, hEq]
      have hlo₂ := hs.lo_lt_head
      rw [hhead] at hlo₂
      omega
  refine ⟨V, ?_, by simpa [hYC_nil] using hV_flat, ?_⟩
  · rw [hU_split]
    simp [hV_len]
  rw [hU_split, hu_xy]
  simpa [GWSplit.z] using add_le_add hV_wpl (le_refl s.z)

/-- **Right-Type 2 surgery** for Theorem A: when `k` is the rightmost leaf of `u_x` and `k + 1` is
the leftmost leaf of `u_last`, we have `u_x = .branch L_x (.leaf s.x)` and
`u_last = .branch (.leaf s.y) R_y`; inserting `s.z` after `X` into `U_pre ++ [L_x]` and pairing its
last tree with `R_y` yields the reduced forest `V`. -/
private theorem reduce_rightType2 (s : GWSplit β) {T : CodeTree β} {d' : ℕ}
    {ldP ldQ : List (CodeTree β × ℕ)} {U : List (CodeTree β)} {X Y_C : List β}
    (hs : UniformSliceRange d' T s.A.length (s.A.length + s.B.length + 1) ldP ldQ U)
    (hX_len : X.length = s.A.length - (flatLeaves ldP).length)
    (hU_flat : forestLeaves U = X ++ s.B ++ [s.x, s.y] ++ Y_C)
    (hXB_nn : ∀ a ∈ X ++ s.B, 0 ≤ a)
    (hz_X : ∀ hX : X ≠ [], s.z ≤ X.getLast hX)
    (hdk : (depths T)[s.A.length + s.B.length]? = some (d' + 1))
    (hdk1 : (depths T)[s.A.length + s.B.length + 1]? = some (d' + 1))
    (hWk : T.leaves[s.A.length + s.B.length]? = some s.x)
    (hWk1 : T.leaves[s.A.length + s.B.length + 1]? = some s.y)
    (hRT2 : ¬ (flatLeaves (ldP ++ U.dropLast.map (·, d'))).length ≤ s.A.length + s.B.length) :
    ∃ V : List (CodeTree β),
      V.length = U.length ∧
      forestLeaves V = X ++ [s.z] ++ s.B ++ Y_C ∧
      forestWpl V + s.z ≤ forestWpl U := by
  set k := s.A.length + s.B.length
  set sP := (flatLeaves ldP).length
  set U_init := U.dropLast
  set u_last := U.getLast hs.nonempty
  have hU_split : U = U_init ++ [u_last] := (List.dropLast_append_getLast hs.nonempty).symm
  set s_last := (flatLeaves (ldP ++ U_init.map (·, d'))).length
  have hs_last_eq : s_last = sP + (forestLeaves U_init).length := by simp [s_last, sP]
  have hs_last_k1 : s_last = k + 1 := by
    have hhi₁ : sP + (forestLeaves U_init).length ≤ k + 1 := hs.dropLast_le_hi
    omega
  have hsplit_last : (cutAtDepth d' T).leafDepths =
      (ldP ++ U_init.map (·, d')) ++ (u_last, d') :: ldQ := by
    rw [hs.leafDepths_eq, hU_split]
    simp [List.append_assoc]
  have hk1_rel : k + 1 - s_last < u_last.leaves.length := by
    have h1 := u_last.one_le_length_leaves
    omega
  obtain ⟨hdk1_rel, hlk1_opt⟩ := cutAtDepth_rel_depth_one hsplit_last hk1_rel (by omega) hdk1
  have hsub0 : k + 1 - s_last = 0 := by omega
  obtain ⟨R_y, hu_last_br⟩ :=
    eq_branch_leaf_right_of_first_depth_one (by simpa only [hsub0] using hdk1_rel)
  have hly : u_last.leaves[0]'(by have := u_last.one_le_length_leaves; omega) = s.y := by
    have hlk1 : u_last.leaves[k + 1 - s_last]'hk1_rel = s.y :=
      Option.some.inj (hlk1_opt.symm.trans hWk1)
    simpa only [hsub0] using hlk1
  have hu_y : u_last = .branch (.leaf s.y) R_y := hly ▸ hu_last_br
  -- Split `U_init = U_pre ++ [u_x]` and determine `u_x = .branch L_x (.leaf s.x)`.
  have hUinit_ne : U_init ≠ [] := fun hnil => by
    simp only [hnil, forestLeaves_nil, List.length_nil, add_zero] at hs_last_eq
    have hlo₁ := hs.prefix_le_lo
    omega
  set U_pre := U_init.dropLast
  set u_x := U_init.getLast hUinit_ne
  have hUinit_split : U_init = U_pre ++ [u_x] := (List.dropLast_append_getLast hUinit_ne).symm
  have hU_split2 : U = U_pre ++ [u_x, u_last] := by
    rw [hU_split, hUinit_split, List.append_assoc]
    rfl
  have hsplit_ux : (cutAtDepth d' T).leafDepths =
      (ldP ++ U_pre.map (·, d')) ++ (u_x, d') :: ((u_last, d') :: ldQ) := by
    rw [hs.leafDepths_eq, hU_split2]
    simp [List.append_assoc]
  set s_x := (flatLeaves (ldP ++ U_pre.map (·, d'))).length
  have hux_end : s_x + u_x.leaves.length = k + 1 := by
    rw [hUinit_split] at hs_last_eq
    simp only [s_x, sP, flatLeaves_append, flatLeaves_map_pair, forestLeaves_append,
      forestLeaves_cons, forestLeaves_nil, List.append_nil, List.length_append] at hs_last_eq ⊢
    omega
  have hux_pos := u_x.one_le_length_leaves
  obtain ⟨hdk_ux, hlx_opt⟩ := cutAtDepth_rel_depth_one hsplit_ux
    (j := u_x.leaves.length - 1) (by omega) (by omega) hdk
  obtain ⟨L_x, hux_br⟩ := eq_branch_left_leaf_of_last_depth_one hdk_ux
  have hu_x : u_x = .branch L_x (.leaf s.x) :=
    Option.some.inj (hlx_opt.symm.trans hWk) ▸ hux_br
  -- Insert `s.z` after `X` into `U_pre ++ [L_x]` and graft its last tree with `R_y`.
  have hL_flat : (forestLeaves (U_pre ++ [L_x]) ++ [s.x, s.y]) ++ R_y.leaves =
      (X ++ s.B ++ [s.x, s.y]) ++ Y_C := by
    rw [← hU_flat, hU_split2, hu_x, hu_y]
    simp [List.append_assoc]
  have hpair_inj := List.append_inj hL_flat (by
    rw [hu_x, CodeTree.leaves_branch, CodeTree.leaves_leaf] at hux_end
    simp only [s_x, flatLeaves_append, flatLeaves_map_pair, forestLeaves_append,
      forestLeaves_cons, forestLeaves_nil, List.append_nil, List.length_append,
      List.length_cons, List.length_nil] at hux_end ⊢
    have hlo₁ := hs.prefix_le_lo
    omega)
  have hM_flat : forestLeaves (U_pre ++ [L_x]) = X ++ s.B :=
    List.append_cancel_right (by simpa [List.append_assoc] using hpair_inj.1)
  obtain ⟨M', hM'_len, hM'_flat, hM'_wpl, hM'_last⟩ := insertAfterPrefix_le hM_flat hXB_nn hz_X
    fun u₀ Ms hEq _ => by
      cases hUp : U_pre with
      | nil =>
        simp only [hUp, List.nil_append, List.cons.injEq, forestLeaves_cons, forestLeaves_nil,
          List.append_nil] at hEq hM_flat
        have hlen_eq := congrArg List.length (hEq.1 ▸ hM_flat : u₀.leaves = X ++ s.B)
        simp only [List.length_append] at hlen_eq
        omega
      | cons u' _ =>
        simp only [hUp, List.cons_append, List.cons.injEq] at hEq
        have hhead : U.head hs.nonempty = u₀ := by simp [hU_split2, hUp, hEq.1]
        have hlo₂ := hs.lo_lt_head
        rw [hhead] at hlo₂
        omega
  obtain ⟨hM'_ne, hlast_wt⟩ :=
    hM'_last (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  rw [List.getLast_concat] at hlast_wt
  set M'_init := M'.dropLast
  set L'_x := M'.getLast hM'_ne
  have hM'_split : M' = M'_init ++ [L'_x] := (List.dropLast_append_getLast hM'_ne).symm
  have hM'_leaves : forestLeaves M'_init ++ L'_x.leaves = forestLeaves M' := by
    rw [hM'_split]
    simp
  refine ⟨M'_init ++ [.branch L'_x R_y], ?_, ?_, ?_⟩
  · rw [hU_split2]
    simp [M'_init, hM'_len]
  · rw [forestLeaves_append, forestLeaves_cons, forestLeaves_nil, List.append_nil,
      CodeTree.leaves_branch, ← List.append_assoc, hM'_leaves, hM'_flat, hpair_inj.2]
  · rw [hU_split2, hu_x, hu_y]
    rw [hM'_split] at hM'_wpl
    simp only [forestWpl_append, forestWpl_cons, forestWpl_nil, add_zero,
      CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_leaf,
      CodeTree.weight_leaf, zero_add, id_eq, GWSplit.z] at hM'_wpl ⊢
    calc forestWpl M'_init + (L'_x.weightedPathLength id + R_y.weightedPathLength id +
              (L'_x.weight id + R_y.weight id)) + (s.x + s.y)
        = (forestWpl M'_init + L'_x.weightedPathLength id) + R_y.weightedPathLength id +
            (L'_x.weight id + R_y.weight id) + (s.x + s.y) := by ac_rfl
      _ ≤ (forestWpl U_pre + L_x.weightedPathLength id) + R_y.weightedPathLength id +
            (L_x.weight id + R_y.weight id) + (s.x + s.y) :=
            add_le_add (add_le_add (add_le_add hM'_wpl le_rfl) (add_le_add hlast_wt le_rfl)) le_rfl
      _ = forestWpl U_pre + ((L_x.weightedPathLength id + (L_x.weight id + s.x)) +
            (R_y.weightedPathLength id + (s.y + R_y.weight id))) := by ac_rfl

/-- **Theorem A**: given an optimal alphabetic tree `T₀` on `W = A ++ B ++ [x, y] ++ C`, there
exists an alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C` with
`T'.weightedPathLength id + (x + y) ≤ T₀.weightedPathLength id`. -/
theorem exists_reduced_add_le
    (s : GWSplit β) {T₀ : CodeTree β} (hopt₀ : IsAlphabeticOptimal id s.W T₀) :
    ∃ T' : CodeTree β,
      T'.leaves = s.W' ∧
      T'.weightedPathLength id + s.z ≤ T₀.weightedPathLength id := by
  set k := s.A.length + s.B.length
  have hW_len : s.W.length = k + 2 + s.C.length := s.length_W
  -- Phase 1 (Step A0): equalize the depths of leaves `k` and `k + 1` at `d' + 1`.
  obtain ⟨T, hopt, d', hdk, hdk1⟩ := exists_equal_depth_optimal hopt₀ s.hnn
    (k := k) (by omega) s.W_k_le_k2
    (fun h1 => le_of_lt (s.W_getElem_k1 ▸ s.y_lt_W_prev h1))
  have hT_leaves : T.leaves = s.W := hopt.1
  have hT_dlen : (depths T).length = s.W.length := by rw [length_depths, hT_leaves]
  have hdk_eq : (depths T)[k]'(by omega) = d' + 1 :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hdk)
  have hdk1_eq : (depths T)[k + 1]'(by omega) = d' + 1 :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hdk1)
  -- Phase 2 (Claim A1): every leaf in `[s.A.length, k + 1]` has depth `≥ d'`, yielding a uniform
  -- slice `U` of `cutAtDepth d' T`.
  have hA1 := depth_ge_of_optimal_W s hopt hdk
  have hge_all : ∀ p (hp : p < (depths T).length),
      s.A.length ≤ p → p ≤ k + 1 → d' ≤ (depths T)[p]'hp := fun p hp hlo hhi => by
    by_cases hlt : p < k
    · exact hA1 p hp hlo hlt
    · rcases (by omega : p = k ∨ p = k + 1) with rfl | rfl <;> omega
  obtain ⟨ldP, ldQ, U, hs⟩ :=
    cutAtDepth_sliceRange_uniform d' T (by omega : s.A.length ≤ k + 1)
      (by rw [hT_leaves]; omega) hge_all
  set sP := (flatLeaves ldP).length
  have hsP_le : sP ≤ s.A.length := hs.prefix_le_lo
  have hhi₂ : k + 1 < sP + (forestLeaves U).length := hs.hi_lt_end
  have hW_eq : flatLeaves ldP ++ forestLeaves U ++ flatLeaves ldQ = s.W := by
    rw [← hT_leaves, leaves_eq_flatLeaves_cutAtDepth d' T, hs.leafDepths_eq]
    simp
  set X := s.A.drop sP
  have hA_split : s.A = flatLeaves ldP ++ X := by
    have h1 := congrArg (List.take sP) hW_eq
    rw [List.append_assoc, List.take_left] at h1
    have hldP_take : flatLeaves ldP = s.A.take sP := by
      simpa [List.append_assoc, List.take_append_of_le_length hsP_le] using h1
    rw [hldP_take]
    exact (List.take_append_drop sP s.A).symm
  set rLen := sP + (forestLeaves U).length - (k + 2)
  set Y_C := s.C.take rLen
  have hC_split : s.C = Y_C ++ flatLeaves ldQ := by
    have h1 := congrArg (List.drop (sP + (forestLeaves U).length)) hW_eq
    have hpre_len : (s.A ++ s.B ++ [s.x, s.y]).length = k + 2 := by
      simp [k]
      omega
    rw [← List.length_append, List.drop_left, List.length_append, GWSplit.W, List.drop_append,
      List.drop_eq_nil_of_le (by simp; omega), List.nil_append, hpre_len] at h1
    exact h1 ▸ (List.take_append_drop rLen s.C).symm
  have hU_flat : forestLeaves U = X ++ s.B ++ [s.x, s.y] ++ Y_C :=
    List.append_cancel_right (bs := flatLeaves ldQ) <|
      List.append_cancel_left (as := flatLeaves ldP) <| by
        rw [← List.append_assoc, hW_eq, GWSplit.W, hA_split, hC_split]
        simp [List.append_assoc]
  have hXB_nn : ∀ a ∈ X ++ s.B, 0 ≤ a := fun a ha => s.hnn a <| by
    rw [hA_split]
    simp only [List.mem_append] at ha ⊢
    tauto
  have hz_X : ∀ hX : X ≠ [], s.z ≤ X.getLast hX := fun hX => by
    have hX_pos : 0 < X.length := List.length_pos_iff.mpr hX
    have hAne : s.A ≠ [] := List.ne_nil_of_length_pos (by simp [X] at hX_pos; omega)
    have hlast : X.getLast hX = s.A.getLast hAne :=
      (List.getLast_append_right (l := flatLeaves ldP) hX).symm.trans (by simp [← hA_split])
    exact hlast ▸ s.hA hAne
  have hWk : T.leaves[k]? = some s.x := by
    rw [hT_leaves, List.getElem?_eq_getElem (by omega), s.W_getElem_k]
  have hWk1 : T.leaves[k + 1]? = some s.y := by
    rw [hT_leaves, List.getElem?_eq_getElem (by omega), s.W_getElem_k1]
  have hX_len : X.length = s.A.length - sP := List.length_drop
  have hYC_len : Y_C.length = rLen := by
    have hr_le : rLen ≤ s.C.length := by
      have htot := congrArg List.length hW_eq
      rw [hW_len] at htot
      simp only [List.length_append] at htot
      omega
    rw [List.length_take]
    omega
  -- Phase 3: construct the reduced slice `V` via Right-Type 1 or Right-Type 2 and replace.
  have hV_ex : ∃ V : List (CodeTree β),
      V.length = U.length ∧
      forestLeaves V = X ++ [s.z] ++ s.B ++ Y_C ∧
      forestWpl V + s.z ≤ forestWpl U := by
    by_cases hRT1 : (flatLeaves (ldP ++ U.dropLast.map (·, d'))).length ≤ k
    · exact reduce_rightType1 s hs hX_len hYC_len hU_flat hXB_nn hz_X hdk hdk1 hWk hWk1 hRT1
    · exact reduce_rightType2 s hs hX_len hU_flat hXB_nn hz_X hdk hdk1 hWk hWk1 hRT1
  obtain ⟨V, hV_len, hV_flat, hV_wpl⟩ := hV_ex
  have hsum : (forestLeaves V).sum = (forestLeaves U).sum := by
    rw [hV_flat, hU_flat]
    simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, GWSplit.z]
    ac_rfl
  obtain ⟨T', hT'_leaves, _, C₀, hT'_cost, hT_cost⟩ :=
    replaceUniformSlice hs.leafDepths_eq hV_len hsum
  refine ⟨T', ?_, ?_⟩
  · rw [hT'_leaves, hV_flat, GWSplit.W', hA_split, hC_split]
    simp [GWSplit.z, List.append_assoc]
  · calc T'.weightedPathLength id + s.z = C₀ + (forestWpl V + s.z) := by rw [hT'_cost, add_assoc]
      _ ≤ C₀ + forestWpl U := add_le_add le_rfl hV_wpl
      _ = T.weightedPathLength id := hT_cost.symm
      _ ≤ T₀.weightedPathLength id := hopt.2 T₀ hopt₀.1

end TheoremA

/-! ## Theorem B: Depth bounds on `W'` and lifting `T'` back to `W` -/

section TheoremB

variable {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]

/-- **Part B1**: in an optimal alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C`, every leaf
in `B` has depth `≥ d_z` (the depth of `x + y`). -/
private theorem depth_le_of_optimal_W'
    (s : GWSplit β) {T' : CodeTree β} (hopt : IsAlphabeticOptimal id s.W' T')
    {p : ℕ} (hp : p < (depths T').length)
    (hp_lo : s.A.length < p) (hp_hi : p ≤ s.A.length + s.B.length) :
    (depths T')[s.A.length]'(by rw [length_depths, hopt.1]; simp) ≤ (depths T')[p]'hp := by
  set k := s.A.length + s.B.length
  have hT_leaves : T'.leaves = s.W' := hopt.1
  have hW'_len := s.length_W'
  have hT_dlen : (depths T').length = s.W'.length := by rw [length_depths, hT_leaves]
  set dz := (depths T')[s.A.length]'(by omega)
  by_contra hnot
  have hp_lt_dz : (depths T')[p]'hp < dz := Nat.lt_of_not_ge hnot
  -- Phase 1: choose the leftmost index `p'` in `B` with depth `< dz` and mirror `T'`.
  obtain ⟨p', hp'_lo, hp'_hi, ⟨hp'_lt, hd_lt⟩, hge_before⟩ :=
    Nat.exists_least_between
      (P := fun q => ∃ hq : q < (depths T').length, (depths T')[q]'hq < dz)
      (a := s.A.length + 1) (by omega) ⟨hp, hp_lt_dz⟩
  set d := (depths T')[p']'hp'_lt
  set M := mirror T'
  set n := s.W'.length
  have hM_leaves : M.leaves = s.W'.reverse := by rw [leaves_mirror, hT_leaves]
  have hM_len : M.leaves.length = n := by rw [hM_leaves, List.length_reverse]
  have hM_dlen : (depths M).length = n := by rw [length_depths, hM_len]
  have hM_d : ∀ q (hq : q < n), (depths M)[q]'(by omega) =
      (depths T')[n - 1 - q]'(by omega) := fun q hq => by
    rw [getElem_mirror_depths]
    congr 1
    rw [hT_leaves]
  have hM_l : ∀ q (hq : q < n), M.leaves[q]'(by omega) =
      s.W'[n - 1 - q]'(by omega) := fun q hq => by
    rw [getElem_mirror_leaves]
    simp only [hT_leaves]
    rfl
  have hrev_p' : n - 1 - (n - 1 - p') = p' := by omega
  have hrev_a : n - 1 - (n - 1 - s.A.length) = s.A.length := by omega
  -- Phase 2: slice `cutAtDepth d M` from `n - 1 - p'` to `n - 1 - s.A.length`.
  obtain ⟨ldP, ldQ, pre₂, qv, hqv, ps, L, R, hs⟩ :=
    cutAtDepth_slice_leaf_branches_branch d M (lo := n - 1 - p') (hi := n - 1 - s.A.length)
      (by omega) (by omega)
      (by
        rw [hM_d _ (by omega)]
        simp only [hrev_p']
        rfl)
      (by
        rw [hM_d _ (by omega)]
        simpa only [hrev_a] using hd_lt)
      fun q hq hlo hhi => by
        rw [hM_d q (by omega)]
        rcases eq_or_lt_of_le hlo with rfl | hgt
        · simp only [hrev_p']
          exact le_rfl
        · rcases eq_or_lt_of_le hhi with rfl | hlt
          · simp only [hrev_a]
            exact le_of_lt hd_lt
          · exact le_of_lt (lt_of_lt_of_le hd_lt (Nat.le_of_not_lt fun h =>
              hge_before (n - 1 - q) (by omega) (by omega) ⟨by omega, h⟩))
  -- Phase 3: apply `shiftRight_contradiction` on `M`: `M.leaves[qv] < z` while the target
  -- subtree contains either `z` or `A.getLast ≥ z`.
  have hv_lt_z : M.leaves[qv]'hqv < s.z := by
    rw [hM_l qv (by omega)]
    have := hs.lo_le_qv
    have := hs.qv_lt_pre₂
    have := hs.pre₂_le_hi
    exact s.W'_lt_z_of_B (by omega) (by omega) _
  have hbr_nn : ∀ a ∈ (CodeTree.branch L R).leaves, 0 ≤ a := fun a ha =>
    s.hnn' a (List.mem_reverse.mp (by
      rw [← hM_leaves, leaves_eq_flatLeaves_cutAtDepth d M, hs.pre₂_eq]
      simp only [flatLeaves_append, flatLeaves_cons, List.mem_append]
      exact Or.inr (Or.inl ha)))
  have hL_nn : ∀ a ∈ L.leaves, 0 ≤ a := fun a ha => hbr_nn a (by simp [ha])
  have hR_nn : ∀ a ∈ R.leaves, 0 ≤ a := fun a ha => hbr_nn a (by simp [ha])
  have hgt_of_mem : ∀ {u : CodeTree β} {b : β}, (∀ a ∈ u.leaves, 0 ≤ a) →
      b ∈ u.leaves → s.z ≤ b → (CodeTree.leaf (M.leaves[qv]'hqv)).weight id < u.weight id :=
    fun hu hb hzb => by
      rw [CodeTree.weight_leaf, CodeTree.weight_eq_sum_leaves, List.map_id, id_eq]
      exact lt_of_lt_of_le hv_lt_z (hzb.trans (List.single_le_sum hu _ hb))
  set s₂ := (flatLeaves pre₂).length
  have hs₂_le : s₂ ≤ n - 1 - s.A.length := hs.pre₂_le_hi
  have hhi_lt : n - 1 - s.A.length < s₂ + (CodeTree.branch L R).leaves.length := hs.hi_lt_end
  have hz_at : (CodeTree.branch L R).leaves[n - 1 - s.A.length - s₂]'(by omega) = s.z := by
    rw [cutAtDepth_block_leaf hs.pre₂_eq rfl (idx := n - 1 - s.A.length) (by omega) (by omega)
        (by omega),
      hM_l _ (by omega)]
    simpa only [hrev_a] using getElem_splice1_z _
  refine shiftRight_contradiction (isAlphabeticOptimal_mirror hopt) hs.slice_eq ?_
  by_cases hinL : n - 1 - s.A.length - s₂ < L.leaves.length
  · cases hL : L with
    | branch P_L P_R =>
      rw [getElem_leaves_branch_left L R hinL] at hz_at
      refine Or.inr ⟨P_L, P_R, rfl, hgt_of_mem (hL ▸ hL_nn) ?_ le_rfl⟩
      rw [← hz_at, ← hL]
      exact List.getElem_mem hinL
    | leaf _ =>
      have h1R := R.one_le_length_leaves
      have hs₂_eq : s₂ = n - 1 - s.A.length := by
        have := hs.pre₂_le_hi
        simp [hL] at hinL
        omega
      have hhi1_lt : s₂ + 1 < M.leaves.length := by
        rw [leaves_eq_flatLeaves_cutAtDepth d M, hs.pre₂_eq]
        simp [hL, s₂]
        omega
      have hAne : s.A ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hR0 : R.leaves[0]'(by omega) = s.A.getLast hAne := by
        have hq := cutAtDepth_block_leaf hs.pre₂_eq rfl (j := 1) (by simp [hL]; omega)
          (by omega) hhi1_lt
        have hbr1 : (CodeTree.branch L R).leaves[1]'(by simp [hL]; omega) =
            R.leaves[0]'(by omega) := by
          simp [hL]
        rw [hbr1] at hq
        rw [hq, hM_l _ (by omega)]
        have hrev_s2 : n - 1 - (s₂ + 1) = s.A.length - 1 := by omega
        simp only [hrev_s2, List.getLast_eq_getElem hAne]
        exact getElem_splice1_A (by omega)
      exact Or.inl (hgt_of_mem hR_nn (hR0 ▸ List.getElem_mem (by omega)) (s.hA hAne))
  · have hidxR : n - 1 - s.A.length - s₂ - L.leaves.length < R.leaves.length := by
      have hhi_lt := hs.hi_lt_end
      simp only [CodeTree.leaves_branch, List.length_append] at hhi_lt
      omega
    rw [getElem_leaves_branch_right L R (by omega) hidxR] at hz_at
    exact Or.inl (hgt_of_mem hR_nn (hz_at ▸ List.getElem_mem hidxR) le_rfl)

/-- **Part B2**: in an optimal alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C`, every leaf
in `B` has depth `≤ d_z + 1`. -/
private theorem depth_le_succ_of_optimal_W'
    (s : GWSplit β) {T' : CodeTree β} (hopt : IsAlphabeticOptimal id s.W' T')
    {p : ℕ} (hp : p < (depths T').length)
    (hp_lo : s.A.length < p) (hp_hi : p ≤ s.A.length + s.B.length) :
    (depths T')[p]'hp ≤ (depths T')[s.A.length]'(by rw [length_depths, hopt.1]; simp) + 1 := by
  have hW'_len := s.length_W'
  have hT_dlen : (depths T').length = s.W'.length := by rw [length_depths, hopt.1]
  by_contra hnot
  refine contradiction_of_deep_after_shallow hopt hp_lo (by omega) rfl (by omega)
    (fun q hq hlo hhi => ?_) fun qv hqv hqv_lo hqv_hi _ S pos hget _ hpos_le hp_lt h2S => ?_
  · rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact le_rfl
    · exact depth_le_of_optimal_W' s hopt hq hgt (hhi.trans hp_hi)
  · have hv_le_z : s.W'[qv]'hqv ≤ s.z := by
      rcases eq_or_lt_of_le hqv_lo with rfl | hgt
      · exact le_of_eq (getElem_splice1_z _)
      · exact le_of_lt (s.W'_lt_z_of_B hgt (by omega) hqv)
    rcases adj_sum_le_weight_of_covers s.hnn' hget hpos_le hp_lt h2S with ⟨h1, hle⟩ | ⟨_, _, hle⟩
    · exact (lt_of_le_of_lt hv_le_z (s.W'_adj_sum_gt h1 (by omega) hp_hi)).trans_le hle
    · have hgt := s.W'_adj_sum_gt (q := p - 1) (by omega) (by omega) (by omega)
      have hpred : p - 1 + 1 = p := by omega
      simp only [hpred] at hgt
      exact (lt_of_le_of_lt hv_le_z hgt).trans_le hle

/-- Specification of lifting an optimal tree `T'` on `s.W'` back to an alphabetic tree `T` on
`s.W`, preserving the depth blocks `dA`, `dB`, `dC` of `A`, `B`, `C`, placing `x` and `y` at
depth `dz + 1`, and achieving exact cost `T'.weightedPathLength id + s.z`. -/
structure LiftSpec (s : GWSplit β) (T' T : CodeTree β)
    (dA dB dC : List ℕ) (dz : ℕ) : Prop where
  /-- The lifted tree has left-to-right leaves `s.W`. -/
  leaves_eq : T.leaves = s.W
  /-- Depth block `dA` has the length of `s.A`. -/
  length_dA : dA.length = s.A.length
  /-- Depth block `dB` has the length of `s.B`. -/
  length_dB : dB.length = s.B.length
  /-- Reduced tree depths decompose as `dA ++ [dz] ++ dB ++ dC`. -/
  depths_reduced : depths T' = dA ++ [dz] ++ dB ++ dC
  /-- Lifted tree depths decompose as `dA ++ dB ++ [dz + 1, dz + 1] ++ dC`. -/
  depths_lifted : depths T = dA ++ dB ++ [dz + 1, dz + 1] ++ dC
  /-- Exact cost increase `s.z = x + y`. -/
  wpl_eq : T.weightedPathLength id = T'.weightedPathLength id + s.z

/-- Straddling-block case of Part B3: when `s.B.length < (forestLeaves U_rest).length`, the final
block `u_last` extends into `s.C`, splits as `.branch (.leaf b_last) R`, and lifts into
`U_in ++ [.branch (.leaf b_last) (.leaf s.x), .branch (.leaf s.y) R]`. -/
private theorem lift_straddling_block (s : GWSplit β) {T' : CodeTree β} {dz : ℕ}
    {ldP ldQ : List (CodeTree β × ℕ)} {U_rest : List (CodeTree β)}
    (hopt : IsAlphabeticOptimal id s.W' T')
    (hdz : dz = (depths T')[s.A.length]'(by rw [length_depths, hopt.1]; simp))
    (hs : LeafSliceRange dz T' s.A.length (s.A.length + s.B.length) s.z ldP ldQ U_rest)
    (hrest_leaves : forestLeaves U_rest ++ flatLeaves ldQ = s.B ++ s.C)
    (hne : (forestLeaves U_rest).length ≠ s.B.length) :
    ∃ (V : List (CodeTree β)) (dB dC : List ℕ),
      dB.length = s.B.length ∧
      forestDepths dz U_rest ++ flatDepths ldQ = dB ++ dC ∧
      V.length = U_rest.length + 1 ∧
      forestLeaves V ++ flatLeaves ldQ = s.B ++ [s.x, s.y] ++ s.C ∧
      forestDepths dz V ++ flatDepths ldQ = dB ++ [dz + 1, dz + 1] ++ dC ∧
      forestWpl V = forestWpl U_rest + s.z := by
  set k := s.A.length + s.B.length
  have hW'_len := s.length_W'
  have hT_dlen : (depths T').length = s.W'.length := by rw [length_depths, hopt.1]
  have hhi₁ := hs.dropLast_le_hi
  have hhi₂ := hs.hi_lt_end
  have hU_rest_ne : U_rest ≠ [] := fun hnil => by
    rw [hnil] at hhi₂ hne
    simp only [forestLeaves_nil, List.length_nil] at hhi₂ hne
    omega
  have hB_pos : 0 < s.B.length := by
    rw [List.dropLast_cons_of_ne_nil hU_rest_ne] at hhi₁
    simp only [forestLeaves_cons, CodeTree.leaves_leaf, List.length_append,
      List.length_singleton] at hhi₁
    omega
  set U_in := U_rest.dropLast
  set u_last := U_rest.getLast hU_rest_ne
  have hU_rest_split : U_rest = U_in ++ [u_last] := (List.dropLast_append_getLast hU_rest_ne).symm
  set s_last := (flatLeaves (ldP ++ (.leaf s.z :: U_in).map (·, dz))).length
  have hs_last_eq : s_last = s.A.length + 1 + (forestLeaves U_in).length := by
    simp [s_last, hs.prefix_len]
    omega
  have hs_last_le : s_last ≤ k := by
    rw [hU_rest_split, ← List.cons_append, List.dropLast_concat] at hhi₁
    simp only [forestLeaves_cons, CodeTree.leaves_leaf, List.length_append,
      List.length_singleton] at hhi₁
    omega
  have hsplit_last : (cutAtDepth dz T').leafDepths =
      (ldP ++ (.leaf s.z :: U_in).map (·, dz)) ++ (u_last, dz) :: ldQ := by
    rw [hs.leafDepths_eq, hU_rest_split]
    simp [List.append_assoc]
  have hlast_pos_lt : k - s_last + 1 < u_last.leaves.length := by
    have hlen_U :
        (forestLeaves U_rest).length = (forestLeaves U_in).length + u_last.leaves.length := by
      rw [hU_rest_split]
      simp
    omega
  have hd_last_eq1 : (depths u_last)[k - s_last]'(by rw [length_depths]; omega) = 1 := by
    have hblk := cutAtDepth_block_depth hsplit_last (idx := k) (j := k - s_last) (by omega)
      (by omega) (by omega)
    have hle := depth_le_succ_of_optimal_W' s hopt (p := k) (by omega) (by omega) le_rfl
    have hpos := pos_of_mem_depths_of_two_le (by omega)
      (List.getElem_mem (l := depths u_last) (n := k - s_last) (by rw [length_depths]; omega))
    omega
  obtain ⟨hj0, R, hu_last_eq⟩ :=
    eq_branch_leaf_right_of_nonlast_depth_one hlast_pos_lt hd_last_eq1
  set b_last := u_last.leaves[0]'(by omega)
  have hUin_len : (forestLeaves U_in).length = s.B.length - 1 := by omega
  have hBC_inj := List.append_inj
    (show (forestLeaves U_in ++ [b_last]) ++ (R.leaves ++ flatLeaves ldQ) = s.B ++ s.C by
      rw [hU_rest_split, hu_last_eq] at hrest_leaves
      simpa [List.append_assoc] using hrest_leaves)
    (by simp [hUin_len]; omega)
  have hbr_d (a b : β) :
      (depths (.branch (.leaf a) (.leaf b))).map (· + dz) = [dz + 1, dz + 1] := by
    simp [depths_branch, Nat.add_comm 1 dz]
  refine ⟨U_in ++ [.branch (.leaf b_last) (.leaf s.x), .branch (.leaf s.y) R],
    forestDepths dz U_in ++ [dz + 1], (depths R).map (· + (dz + 1)) ++ flatDepths ldQ,
    ?_,
    by simp [hU_rest_split, hu_last_eq, depths_branch_leaf_map, List.append_assoc],
    ?_,
    by simp [← hBC_inj.1, ← hBC_inj.2, List.append_assoc],
    by simp [hbr_d, depths_branch_leaf_map, List.append_assoc], ?_⟩
  · simp only [List.length_append, length_forestDepths, List.length_singleton, hUin_len]
    omega
  · rw [hU_rest_split]
    simp
  rw [hU_rest_split, hu_last_eq]
  simp only [forestWpl_append, forestWpl_cons, forestWpl_nil, add_zero,
    CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_leaf,
    CodeTree.weight_leaf, zero_add, id_eq, GWSplit.z]
  ac_rfl

/-- **Part B3 (Theorem B)**: any optimal alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C`
lifts to an alphabetic tree `T` on `W = A ++ B ++ [x, y] ++ C` satisfying `LiftSpec`. -/
theorem exists_lift_of_optimal
    (s : GWSplit β) {T' : CodeTree β} (hopt : IsAlphabeticOptimal id s.W' T') :
    ∃ (T : CodeTree β) (dA dB dC : List ℕ) (dz : ℕ), LiftSpec s T' T dA dB dC dz := by
  set k := s.A.length + s.B.length
  have hT_leaves : T'.leaves = s.W' := hopt.1
  have hW'_len := s.length_W'
  have hT_dlen : (depths T').length = s.W'.length := by rw [length_depths, hT_leaves]
  have ha_lt : s.A.length < (depths T').length := by omega
  set dz := (depths T')[s.A.length]'ha_lt
  -- Phase 1 (Part B1): every leaf in `[s.A.length, k]` has depth `≥ dz`; extract uniform slice.
  have hge_range : ∀ q (hq : q < (depths T').length), s.A.length ≤ q → q ≤ k →
      dz ≤ (depths T')[q]'hq := fun q hq hlo hhi => by
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact le_rfl
    · exact depth_le_of_optimal_W' s hopt hq hgt hhi
  obtain ⟨ldP, ldQ, U_rest, hs⟩ :=
    cutAtDepth_sliceRange_from_leaf dz T' (Nat.le_add_right s.A.length s.B.length)
      (by rw [hT_leaves]; omega) hge_range (List.getElem?_eq_getElem ha_lt)
      (by rw [hT_leaves, s.W'_getElem?_a])
  have hW'_eq : flatLeaves ldP ++ (s.z :: forestLeaves U_rest) ++ flatLeaves ldQ = s.W' := by
    rw [← hT_leaves, leaves_eq_flatLeaves_cutAtDepth dz T', hs.leafDepths_eq]
    simp
  have hldP_leaves : flatLeaves ldP = s.A := by
    have h1 := congrArg (List.take s.A.length) hW'_eq
    rw [List.append_assoc, ← hs.prefix_len, List.take_left, hs.prefix_len] at h1
    simpa [List.append_assoc] using h1
  have hT'_depths :
      depths T' = flatDepths ldP ++ (dz :: (forestDepths dz U_rest ++ flatDepths ldQ)) := by
    rw [depths_eq_flatDepths_cutAtDepth dz T', hs.leafDepths_eq]
    simp [List.append_assoc]
  have hldP_dlen : (flatDepths ldP).length = s.A.length := by
    rw [length_flatDepths, hs.prefix_len]
  have hrest_leaves : forestLeaves U_rest ++ flatLeaves ldQ = s.B ++ s.C := by
    rw [hldP_leaves] at hW'_eq
    have h1 : s.A ++ (s.z :: (forestLeaves U_rest ++ flatLeaves ldQ)) =
        s.A ++ (s.z :: (s.B ++ s.C)) := by simpa [List.append_assoc] using hW'_eq
    exact (List.cons.inj (List.append_cancel_left h1)).2
  -- Phase 2: build the lifted slice `V` (exact fit vs straddling final block).
  have hV_ex : ∃ (V : List (CodeTree β)) (dB dC : List ℕ),
      dB.length = s.B.length ∧
      forestDepths dz U_rest ++ flatDepths ldQ = dB ++ dC ∧
      V.length = U_rest.length + 1 ∧
      forestLeaves V ++ flatLeaves ldQ = s.B ++ [s.x, s.y] ++ s.C ∧
      forestDepths dz V ++ flatDepths ldQ = dB ++ [dz + 1, dz + 1] ++ dC ∧
      forestWpl V = forestWpl U_rest + s.z := by
    by_cases hExact : (forestLeaves U_rest).length = s.B.length
    · have hBC_inj := List.append_inj hrest_leaves hExact
      have hbr_d : (depths (.branch (.leaf s.x) (.leaf s.y))).map (· + dz) = [dz + 1, dz + 1] := by
        simp [depths_branch, Nat.add_comm 1 dz]
      exact ⟨U_rest ++ [.branch (.leaf s.x) (.leaf s.y)], forestDepths dz U_rest, flatDepths ldQ,
        by rw [length_forestDepths, hExact], rfl, by simp,
        by simp [hBC_inj.1, hBC_inj.2, List.append_assoc],
        by simp [hbr_d, List.append_assoc], by simp [GWSplit.z]⟩
    · exact lift_straddling_block s hopt rfl hs hrest_leaves hExact
  -- Phase 3: apply `replaceUniformSlice` to splice `V` into `cutAtDepth dz T'`.
  obtain ⟨V, dB, dC, hdB_len, hT'_rest, hV_len, hV_l, hV_d, hV_wpl⟩ := hV_ex
  have hsum : (forestLeaves V).sum = (forestLeaves (.leaf s.z :: U_rest)).sum := by
    apply add_right_cancel (b := (flatLeaves ldQ).sum)
    have hU_sum : (forestLeaves (.leaf s.z :: U_rest)).sum + (flatLeaves ldQ).sum =
        s.z + (s.B ++ s.C).sum := by
      rw [← hrest_leaves, List.sum_append]
      simp [add_assoc]
    rw [← List.sum_append, hV_l, hU_sum]
    simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, GWSplit.z]
    ac_rfl
  obtain ⟨T, hT_l, hT_d, C₀, hT_c, hT'_c⟩ :=
    replaceUniformSlice hs.leafDepths_eq (by simpa using hV_len) hsum
  refine ⟨T, flatDepths ldP, dB, dC, dz, ?_, hldP_dlen, hdB_len, ?_, ?_, ?_⟩
  · rw [hT_l, hldP_leaves, List.append_assoc, hV_l]
    simp [List.append_assoc]
  · rw [hT'_depths, hT'_rest]
    simp [List.append_assoc]
  · rw [hT_d, List.append_assoc, hV_d]
    simp [List.append_assoc]
  · rw [hT_c, hT'_c, hV_wpl]
    simp [add_assoc]

end TheoremB

end Cslib.Algorithms.Lean.Huffman.GarsiaWachs
