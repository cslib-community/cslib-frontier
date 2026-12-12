/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Pure Range Minimum Query (RMQ) Specification

This module defines the algorithm-independent specification for Range Minimum Queries (RMQ) on
`ℕ → ℕ`, the canonical leftmost argmin function `rmqArgmin`, candidate-combination lemmas for
decomposing range queries into overlapping or contiguous subranges, and the `±1` adjacent
difference predicate `IsPM1`.

## Main definitions

* `Cslib.DataStructure.RMQ.IsRMQ`: range minimum query witness on `[l, r]`.
* `Cslib.DataStructure.RMQ.rmqArgmin`: canonical leftmost argmin of `A` on `[l, r]`.
* `Cslib.DataStructure.RMQ.IsPM1`: adjacent entries of `D` on `[0, m)` differ by `±1`.

## Main results

* `Cslib.DataStructure.RMQ.isRMQ_rmqArgmin`: `rmqArgmin A l r` satisfies `IsRMQ A l r` whenever
  `l ≤ r`.
* `Cslib.DataStructure.RMQ.isRMQ_choose_two`: choosing the smaller of two subrange RMQ witnesses
  over a contiguous or overlapping cover yields an RMQ witness for the union.
* `Cslib.DataStructure.RMQ.isRMQ_choose_four`: four-candidate fold preserving `IsRMQ` over any
  four-piece subrange cover of `[l, r]`.

## Implementation notes

* `IsRMQ` is modeled as a `Prop`-valued `structure` with named fields `left_le`, `le_right`,
  and `min_le` so callers never project through nested conjunctions.
* Public dependencies are restricted strictly to `CslibFrontier.Init` (`pub_deps = 1`), keeping
  the specification decoupled from both Mathlib logarithms and Word-RAM execution infrastructure.
-/

public section

namespace Cslib.DataStructure.RMQ

/-- `IsRMQ A l r idx` states that `idx` lies in `[l, r]` and achieves the minimum of `A` on
`[l, r]`. -/
structure IsRMQ (A : ℕ → ℕ) (l r idx : ℕ) : Prop where
  /-- The witness index is at least the left endpoint `l`. -/
  left_le : l ≤ idx
  /-- The witness index is at most the right endpoint `r`. -/
  le_right : idx ≤ r
  /-- `A idx` is minimal among all indices in `[l, r]`. -/
  min_le : ∀ k, l ≤ k → k ≤ r → A idx ≤ A k

/-- `IsRMQ` is preserved when two arrays agree on `[l, r]`. -/
theorem IsRMQ.congr {A B : ℕ → ℕ} {l r idx : ℕ}
    (h : IsRMQ A l r idx) (heq : ∀ k, l ≤ k → k ≤ r → A k = B k) :
    IsRMQ B l r idx where
  left_le := h.left_le
  le_right := h.le_right
  min_le k hk1 hk2 := by
    rw [← heq idx h.left_le h.le_right, ← heq k hk1 hk2]
    exact h.min_le k hk1 hk2

/-- Auxiliary recursion computing the leftmost minimum index of `A` on `[l, l + d]`. -/
@[expose] def rmqArgminAux (A : ℕ → ℕ) (l : ℕ) : ℕ → ℕ
  | 0 => l
  | d + 1 =>
    let best := rmqArgminAux A l d
    if A (l + d + 1) < A best then l + d + 1 else best

/-- Canonical leftmost argmin of `A` on the closed interval `[l, r]`. -/
@[expose] def rmqArgmin (A : ℕ → ℕ) (l r : ℕ) : ℕ :=
  rmqArgminAux A l (r - l)

private theorem isRMQ_rmqArgminAux (A : ℕ → ℕ) (l d : ℕ) :
    IsRMQ A l (l + d) (rmqArgminAux A l d) := by
  induction d with
  | zero =>
    refine ⟨le_rfl, le_rfl, fun k hk1 hk2 => ?_⟩
    have hkl : k = l := by omega
    subst hkl
    exact le_rfl
  | succ d ih =>
    have h1 := ih.left_le
    have h2 := ih.le_right
    dsimp only [rmqArgminAux]
    split_ifs with hlt
    · refine ⟨by omega, by omega, fun k hk1 hk2 => ?_⟩
      by_cases hkeq : k = l + d + 1
      · subst hkeq
        exact le_rfl
      · exact le_trans (le_of_lt hlt) (ih.min_le k hk1 (by omega))
    · refine ⟨h1, by omega, fun k hk1 hk2 => ?_⟩
      by_cases hkeq : k = l + d + 1
      · subst hkeq
        omega
      · exact ih.min_le k hk1 (by omega)

/-- `rmqArgmin A l r` satisfies `IsRMQ A l r` whenever `l ≤ r`. -/
theorem isRMQ_rmqArgmin (A : ℕ → ℕ) {l r : ℕ} (hlr : l ≤ r) :
    IsRMQ A l r (rmqArgmin A l r) := by
  have h := isRMQ_rmqArgminAux A l (r - l)
  rwa [Nat.add_sub_of_le hlr] at h

/-- Combine two candidate RMQ indices over overlapping or contiguous subranges covering `[l, r]`. -/
theorem isRMQ_choose_two {A : ℕ → ℕ} {l r a b i j : ℕ}
    (hi : IsRMQ A l a i) (hj : IsRMQ A b r j) (hab : b ≤ a + 1) (hlb : l ≤ b) (har : a ≤ r) :
    IsRMQ A l r (if A j < A i then j else i) := by
  have hi1 := hi.left_le
  have hi2 := hi.le_right
  have hj1 := hj.left_le
  have hj2 := hj.le_right
  split_ifs with hlt
  · refine ⟨by omega, hj2, fun k hk1 hk2 => ?_⟩
    by_cases hka : k ≤ a
    · exact le_trans (le_of_lt hlt) (hi.min_le k hk1 hka)
    · exact hj.min_le k (by omega) hk2
  · refine ⟨hi1, by omega, fun k hk1 hk2 => ?_⟩
    by_cases hka : k ≤ a
    · exact hi.min_le k hk1 hka
    · exact le_trans (Nat.le_of_not_lt hlt) (hj.min_le k (by omega) hk2)

/-- Combine four candidate RMQ indices whose subranges lie inside `[l, r]` and cover `[l, r]`. -/
theorem isRMQ_choose_four {A : ℕ → ℕ} {l r a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ i₁ i₂ i₃ i₄ : ℕ}
    (h1 : IsRMQ A a₁ b₁ i₁) (h2 : IsRMQ A a₂ b₂ i₂)
    (h3 : IsRMQ A a₃ b₃ i₃) (h4 : IsRMQ A a₄ b₄ i₄)
    (hsub1 : l ≤ a₁ ∧ b₁ ≤ r) (hsub2 : l ≤ a₂ ∧ b₂ ≤ r)
    (hsub3 : l ≤ a₃ ∧ b₃ ≤ r) (hsub4 : l ≤ a₄ ∧ b₄ ≤ r)
    (hcov : ∀ x, l ≤ x → x ≤ r →
      (a₁ ≤ x ∧ x ≤ b₁) ∨ (a₂ ≤ x ∧ x ≤ b₂) ∨ (a₃ ≤ x ∧ x ≤ b₃) ∨ (a₄ ≤ x ∧ x ≤ b₄)) :
    let best0 := if A i₂ < A i₁ then i₂ else i₁
    let best1 := if A i₃ < A best0 then i₃ else best0
    IsRMQ A l r (if A i₄ < A best1 then i₄ else best1) := by
  dsimp only
  set best0 := if A i₂ < A i₁ then i₂ else i₁
  set best1 := if A i₃ < A best0 then i₃ else best0
  set best2 := if A i₄ < A best1 then i₄ else best1
  have hm1 : l ≤ i₁ ∧ i₁ ≤ r := ⟨le_trans hsub1.1 h1.left_le, le_trans h1.le_right hsub1.2⟩
  have hm2 : l ≤ i₂ ∧ i₂ ≤ r := ⟨le_trans hsub2.1 h2.left_le, le_trans h2.le_right hsub2.2⟩
  have hm3 : l ≤ i₃ ∧ i₃ ≤ r := ⟨le_trans hsub3.1 h3.left_le, le_trans h3.le_right hsub3.2⟩
  have hm4 : l ≤ i₄ ∧ i₄ ≤ r := ⟨le_trans hsub4.1 h4.left_le, le_trans h4.le_right hsub4.2⟩
  have hmem0 : l ≤ best0 ∧ best0 ≤ r := by
    dsimp only [best0]
    split_ifs <;> assumption
  have hmem1 : l ≤ best1 ∧ best1 ≤ r := by
    dsimp only [best1]
    split_ifs <;> assumption
  have hmem2 : l ≤ best2 ∧ best2 ≤ r := by
    dsimp only [best2]
    split_ifs <;> assumption
  have hle : A best2 ≤ A i₁ ∧ A best2 ≤ A i₂ ∧ A best2 ≤ A i₃ ∧ A best2 ≤ A i₄ := by
    have h01 : A best0 ≤ A i₁ := by
      dsimp only [best0]
      split_ifs <;> omega
    have h02 : A best0 ≤ A i₂ := by
      dsimp only [best0]
      split_ifs <;> omega
    have h10 : A best1 ≤ A best0 := by
      dsimp only [best1]
      split_ifs <;> omega
    have h13 : A best1 ≤ A i₃ := by
      dsimp only [best1]
      split_ifs <;> omega
    have h21 : A best2 ≤ A best1 := by
      dsimp only [best2]
      split_ifs <;> omega
    have h24 : A best2 ≤ A i₄ := by
      dsimp only [best2]
      split_ifs <;> omega
    omega
  refine ⟨hmem2.1, hmem2.2, fun x hxl hxr => ?_⟩
  rcases hcov x hxl hxr with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact le_trans hle.1 (h1.min_le x ha hb)
  · exact le_trans hle.2.1 (h2.min_le x ha hb)
  · exact le_trans hle.2.2.1 (h3.min_le x ha hb)
  · exact le_trans hle.2.2.2 (h4.min_le x ha hb)

/-- A function `D : ℕ → ℕ` satisfies the `±1` adjacent-difference property on `[0, m)`. -/
@[expose] def IsPM1 (D : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ i, i + 1 < m → D (i + 1) = D i + 1 ∨ D i = D (i + 1) + 1

end Cslib.DataStructure.RMQ
