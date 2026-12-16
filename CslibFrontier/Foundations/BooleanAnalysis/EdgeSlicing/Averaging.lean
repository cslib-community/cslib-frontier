/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field

/-!
# Geometric averaging of states (Wang–Zhang, Lemma 2.3, base `a = 3`)

Prototype. States are `s : Fin m → ℕ` in the box `{0, …, k}^m`, weighted by the product of the
geometric weights `p(b) = 2 · 3^b / (3^(k+1) - 1)`. Raising one coordinate by one loses at most a
factor `3` and the mass `p(0)` of the face `s_j = 0`.
-/

@[expose] public section

namespace Cslib.EdgeSlicing

open Finset

variable {m : ℕ}

/-- The box `{0, …, k}^m`. -/
def box (m k : ℕ) : Finset (Fin m → ℕ) := Fintype.piFinset fun _ => range (k + 1)

/-- Geometric weight of a level. -/
noncomputable def pw (k b : ℕ) : ℝ := 2 * 3 ^ b / (3 ^ (k + 1) - 1)

/-- Product weight of a state. -/
noncomputable def W (k : ℕ) (s : Fin m → ℕ) : ℝ := ∏ j, pw k (s j)

theorem den_pos (k : ℕ) : (0 : ℝ) < 3 ^ (k + 1) - 1 := by
  have : (1 : ℝ) < 3 ^ (k + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)
  linarith

theorem pw_nonneg (k b : ℕ) : 0 ≤ pw k b := by
  unfold pw; have := den_pos k; positivity

theorem W_nonneg (k : ℕ) (s : Fin m → ℕ) : 0 ≤ W k s :=
  prod_nonneg fun j _ => pw_nonneg k (s j)

theorem sum_pw (k : ℕ) : ∑ b ∈ range (k + 1), pw k b = 1 := by
  unfold pw
  rw [← Finset.sum_div, ← mul_sum, geom_sum_eq (by norm_num : (3 : ℝ) ≠ 1)]
  have := den_pos k
  field_simp
  ring

theorem pw_succ (k b : ℕ) : pw k (b + 1) = 3 * pw k b := by
  unfold pw; ring

theorem mem_box {k : ℕ} {s : Fin m → ℕ} : s ∈ box m k ↔ ∀ l, s l ≤ k := by
  simp only [box, Fintype.mem_piFinset, mem_range]
  exact forall_congr' fun l => Nat.lt_add_one_iff

theorem sum_W (k : ℕ) : ∑ s ∈ box m k, W k s = 1 := by
  unfold box W
  rw [sum_prod_piFinset]
  simp [sum_pw]

theorem sum_W_zero (k : ℕ) (j : Fin m) :
    ∑ s ∈ (box m k).filter (fun s => s j = 0), W k s = pw k 0 := by
  have hset : (box m k).filter (fun s => s j = 0)
      = Fintype.piFinset (fun l => if l = j then ({0} : Finset ℕ) else range (k + 1)) := by
    ext s
    simp only [mem_filter, box, Fintype.mem_piFinset, mem_range]
    constructor
    · rintro ⟨h1, h2⟩ l
      split_ifs with h
      · subst h; simp [h2]
      · simpa using h1 l
    · intro h
      refine ⟨fun l => ?_, ?_⟩
      · have := h l
        split_ifs at this with hl
        · simp at this; omega
        · simpa using this
      · simpa using h j
  rw [hset]
  unfold W
  rw [← prod_univ_sum]
  have : ∀ l, ∑ b ∈ (if l = j then ({0} : Finset ℕ) else range (k + 1)), pw k b
      = if l = j then pw k 0 else 1 := by
    intro l; split_ifs <;> simp [sum_pw]
  simp_rw [this]
  rw [prod_ite_eq' univ j]
  simp

theorem W_eq (k : ℕ) (s : Fin m → ℕ) (j : Fin m) :
    W k s = pw k (s j) * ∏ l ∈ univ.erase j, pw k (s l) :=
  (mul_prod_erase univ (fun l => pw k (s l)) (mem_univ j)).symm

theorem W_update (k : ℕ) (s : Fin m → ℕ) (j : Fin m) (v : ℕ) :
    W k (Function.update s j v) = pw k v * ∏ l ∈ univ.erase j, pw k (s l) := by
  rw [W_eq k _ j, Function.update_self]
  congr 1
  exact prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]

/-- Raising coordinate `j` by one. -/
def up (s : Fin m → ℕ) (j : Fin m) : Fin m → ℕ := Function.update s j (s j + 1)

/-- **Lemma 2.3** (one coordinate): for `0 ≤ φ ≤ 1`,
`E_s φ(s + δ_j) ≥ (E_s φ(s) - p(0)) / 3`. -/
theorem shift_ge (k : ℕ) (j : Fin m) (φ : (Fin m → ℕ) → ℝ) (h0 : ∀ s, 0 ≤ φ s)
    (h1 : ∀ s, φ s ≤ 1) :
    (∑ s ∈ box m k, W k s * φ s - pw k 0) / 3 ≤ ∑ s ∈ box m k, W k s * φ (up s j) := by
  classical
  -- drop the top layer
  have hdrop : ∑ s ∈ (box m k).filter (fun s => s j < k), W k s * φ (up s j)
      ≤ ∑ s ∈ box m k, W k s * φ (up s j) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun s _ _ => mul_nonneg (W_nonneg k s) (h0 _))
  -- shift bijection
  have hbij : ∑ s ∈ (box m k).filter (fun s => s j < k), W k s * φ (up s j)
      = ∑ s ∈ (box m k).filter (fun s => 0 < s j), (W k s / 3) * φ s := by
    refine sum_nbij' (fun s => up s j) (fun s => Function.update s j (s j - 1)) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [mem_filter, mem_box, up] at hs ⊢
      refine ⟨fun l => ?_, by simp⟩
      by_cases hl : l = j
      · subst hl; simp; omega
      · rw [Function.update_of_ne hl]; exact hs.1 l
    · intro s hs
      simp only [mem_filter, mem_box] at hs ⊢
      refine ⟨fun l => ?_, by have := hs.1 j; have := hs.2; simp; omega⟩
      by_cases hl : l = j
      · subst hl; simp; have := hs.1 l; omega
      · rw [Function.update_of_ne hl]; exact hs.1 l
    · intro s hs
      simp only [up]; funext l
      by_cases hl : l = j
      · subst hl; simp
      · simp [Function.update_of_ne hl]
    · intro s hs
      simp only [mem_filter] at hs
      simp only [up]; funext l
      by_cases hl : l = j
      · subst hl; simp; omega
      · simp [Function.update_of_ne hl]
    · intro s hs
      congr 1
      simp only [up]
      rw [W_update, W_eq k _ j, pw_succ]; ring
  -- split off the face s_j = 0
  have hsplit : ∑ s ∈ box m k, W k s * φ s
      = ∑ s ∈ (box m k).filter (fun s => 0 < s j), W k s * φ s
        + ∑ s ∈ (box m k).filter (fun s => s j = 0), W k s * φ s := by
    rw [← sum_filter_add_sum_filter_not (box m k) (fun s => 0 < s j)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext s; simp [Nat.pos_iff_ne_zero]
  have hface : ∑ s ∈ (box m k).filter (fun s => s j = 0), W k s * φ s ≤ pw k 0 := by
    rw [← sum_W_zero k j]
    exact sum_le_sum fun s _ => mul_le_of_le_one_right (W_nonneg k s) (h1 s)
  have hdiv : ∑ s ∈ (box m k).filter (fun s => 0 < s j), (W k s / 3) * φ s
      = (∑ s ∈ (box m k).filter (fun s => 0 < s j), W k s * φ s) / 3 := by
    rw [Finset.sum_div]; exact sum_congr rfl fun s _ => by ring
  linarith

end Cslib.EdgeSlicing
