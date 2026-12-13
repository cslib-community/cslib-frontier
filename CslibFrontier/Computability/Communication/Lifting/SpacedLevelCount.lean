/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic

/-!
# Counting levels in powers of a tree branching every fourth level

The level of a leaf is zero, and a tuple has weight equal to the sum of its levels.
The tree used in a rank witness needs a nonempty weight class
strictly below the root level with a rapidly decreasing upper tail. We obtain such
a level by maximizing a weighted tail count. This is an original finite argument.

## Main result

* `exists_level_count` gives a level and an exponential bound on the number of heavier tuples.
-/

public section

namespace Cslib.Communication.Lifting.Spaced

open Finset

/-- At level `j` the vertices of a tree branching every fourth level of height `H` have
horizontal indices from `0` to `2^(H-⌈j/4⌉)-1`, in left-to-right order. -/
abbrev Vertex (H : ℕ) := Σ j : Fin (H + 1), Fin (2 ^ (H - (j.val + 3) / 4))

/-- Height above the leaves. -/
@[expose] def level {H : ℕ} (x : Vertex H) : ℕ := x.1.val

/-- The weight of a tuple of vertices is the sum of their individual levels. -/
@[expose] def wt {ι : Type*} [Fintype ι] {H : ℕ} (x : ι → Vertex H) : ℕ := ∑ i, level (x i)

private theorem moment_level (H : ℕ) :
    ∑ v : Vertex H, (7 / 6 : ℝ) ^ level v ≤ 100 * (Fintype.card (Vertex H) : ℝ) := by
  have hle : 2 ^ H ≤ Fintype.card (Vertex H) := by
    rw [Fintype.card_sigma]
    simpa using single_le_sum (s := univ) (f := fun j : Fin (H + 1) =>
      Fintype.card (Fin (2 ^ (H - (j.val + 3) / 4)))) (fun _ _ => Nat.zero_le _) (mem_univ 0)
  have hgeom : ∑ j : Fin (H + 1), (99 / 100 : ℝ) ^ j.val ≤ 100 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (99 / 100 : ℝ) ^ i), range_eq_Ico]
    exact (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (by norm_num)
  calc
    _ ≤ ∑ j : Fin (H + 1), (2 : ℝ) ^ H * (99 / 100 : ℝ) ^ j.val := by
      rw [Fintype.sum_sigma]
      refine sum_le_sum fun j _ => ?_
      simp only [level, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      let k := (j.val + 3) / 4
      have hk : k ≤ H := by unfold k; omega
      have h : (7 / 6 : ℝ) ^ j.val ≤ 2 ^ k * (99 / 100 : ℝ) ^ j.val := by
        rw [← div_le_iff₀ (by positivity), ← div_pow]
        calc
          _ ≤ ((7 / 6 : ℝ) / (99 / 100)) ^ (4 * k) :=
            pow_le_pow_right₀ (by norm_num) (by unfold k; omega)
          _ ≤ 2 ^ k := by
            rw [pow_mul]
            exact pow_le_pow_left₀ (by positivity) (by norm_num) _
      apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℝ) ^ (H - k))).trans
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    _ = (∑ j : Fin (H + 1), (99 / 100 : ℝ) ^ j.val) * (2 : ℝ) ^ H := by
      rw [← mul_sum, mul_comm]
    _ ≤ _ := mul_le_mul hgeom (by exact_mod_cast hle) (by positivity) (by norm_num)

private theorem moment_wt (ι : Type*) [Fintype ι] [DecidableEq ι] (H : ℕ) :
    ∑ x : ι → Vertex H, (7 / 6 : ℝ) ^ wt x ≤
      100 ^ Fintype.card ι * (Fintype.card (ι → Vertex H) : ℝ) := by
  have h := Fintype.prod_sum (fun _ : ι => fun v : Vertex H => (7 / 6 : ℝ) ^ level v)
  simp only [prod_const, card_univ, prod_pow_eq_pow_sum] at h
  unfold wt
  rw [Fintype.card_fun, Nat.cast_pow, ← mul_pow, ← h]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (moment_level H) _

-- The higher moment forces the maximum of the weighted tail below H.
private theorem exists_max_tail {X : Type*} [Fintype X] (f : X → ℕ) {H : ℕ}
    (h : ∑ x, (7 / 6 : ℝ) ^ f x < (28 / 27) ^ H * Fintype.card X) :
    ∃ K < H, 0 < #{x | K ≤ f x} ∧ ∀ a : ℕ,
      #{x | K + a ≤ f x} * 9 ^ a ≤ #{x | K ≤ f x} * 8 ^ a := by
  let score (k : ℕ) := (#{x | k ≤ f x} : ℝ) * (9 / 8) ^ k
  have hzero : score 0 = Fintype.card X := by simp [score]
  have hfar (k : ℕ) (hk : H ≤ k) : score k < score 0 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : (0 : ℝ) ≤ (28 / 27 : ℝ) ^ k)
    calc
      _ = (#{x | k ≤ f x} : ℝ) * (7 / 6) ^ k := by
        unfold score
        rw [mul_assoc, ← mul_pow]
        norm_num
      _ ≤ ∑ x ∈ univ.filter (fun x => k ≤ f x), (7 / 6 : ℝ) ^ f x := by
        rw [← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun x hx =>
          pow_le_pow_right₀ (by norm_num) (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ < _ := h
      _ ≤ score 0 * (28 / 27) ^ k := by
        rw [hzero, mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
  obtain ⟨K, _, hmax⟩ :=
    exists_max_image (range (H + 1)) score ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  have h0 := hmax 0 (mem_range.mpr (Nat.succ_pos _))
  refine ⟨K, lt_of_not_ge fun hK => (hfar K hK).not_ge h0, ?_, fun a => ?_⟩
  · by_contra! hK
    have hz := (hfar H le_rfl).trans_le h0
    rw [show score K = 0 by simp [score, Nat.eq_zero_of_le_zero hK]] at hz
    exact (show 0 ≤ score H from by unfold score; positivity).not_gt hz
  have hb : score (K + a) ≤ score K := by
    rcases lt_or_ge (K + a) H with ha | ha
    · exact hmax _ (mem_range.mpr (Nat.lt_succ_of_lt ha))
    · exact (hfar _ ha).le.trans h0
  unfold score at hb
  rw [pow_add, mul_comm (_ ^ K) (_ ^ a), ← mul_assoc] at hb
  have hc := le_of_mul_le_mul_right hb (by positivity)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hc
  exact_mod_cast hc

/-- Some tree branching every fourth level admits a nonempty tuple level `K` below its height,
with at most `9 * (8/9)^a` times as many tuples at weight at least `K+a` as at `K`.
Clearing denominators makes the estimate directly usable for comparing matrix ranks. -/
theorem exists_level_count (ι : Type*) [Fintype ι] [DecidableEq ι] (a : ℕ) :
    ∃ H K : ℕ, K < H ∧ 0 < #{x : ι → Vertex H | wt x = K} ∧
      #{x : ι → Vertex H | K + a ≤ wt x} * 9 ^ a ≤
        #{x : ι → Vertex H | wt x = K} * 8 ^ a * 9 := by
  obtain ⟨H, hH⟩ := pow_unbounded_of_one_lt ((100 : ℝ) ^ Fintype.card ι)
    (by norm_num : (1 : ℝ) < 28 / 27)
  let : Nonempty (Vertex H) := ⟨⟨0, ⟨0, by positivity⟩⟩⟩
  have hc : 0 < Fintype.card (ι → Vertex H) := Fintype.card_pos
  obtain ⟨K, hK, hpos, hmax⟩ := exists_max_tail (fun x : ι → Vertex H => wt x)
    ((moment_wt ι H).trans_lt (mul_lt_mul_of_pos_right hH (by positivity)))
  have hadd : #{x : ι → Vertex H | K + 1 ≤ wt x} + #{x : ι → Vertex H | wt x = K} =
      #{x : ι → Vertex H | K ≤ wt x} := by
    have h := card_filter_add_card_filter_not (s := {x : ι → Vertex H | K ≤ wt x})
      (fun x => K + 1 ≤ wt x)
    rw [filter_filter, filter_filter] at h
    convert h using 2 <;> congr 1 <;> ext x <;> simp <;> omega
  have hle : #{x : ι → Vertex H | K ≤ wt x} ≤ #{x : ι → Vertex H | wt x = K} * 9 := by
    have h1 := hmax 1
    rw [pow_one, pow_one] at h1
    omega
  refine ⟨H, K, hK, ?_, (hmax a).trans ?_⟩
  · omega
  · rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ hle

end Cslib.Communication.Lifting.Spaced
