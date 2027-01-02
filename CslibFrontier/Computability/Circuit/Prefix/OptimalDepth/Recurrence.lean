/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Circuit.Prefix.ConsistentTree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real two-parameter segment-width recurrence `V_k(d, h)` and diagonal sum `V_k*(D)`

Auxiliary real-valued recurrence `V_k(d, h)`, root-budgeted variant `W_k(r, d, h)`, and diagonal sum
`V_k*(D)` used to bound generalized prefix distribution trees and circuit widths in the proof of
Sergeev's theorem [Sergeev2025PrefixDepth]. These are upper estimates, not the exact consistent
tree-pair widths: `V k d 0 = (3 / 2) ^ d` whereas `maxConsistentWidth k d 0 = 1` for `k ≥ 2`.

## Main definitions

* `Cslib.Circuits.Prefix.V`, `Cslib.Circuits.Prefix.W`, `Cslib.Circuits.Prefix.vStar`: real
  segment-width bound `V_k(d, h)`, root-budgeted bound `W_k(r, d, h)`, and diagonal sum `V_k*(D)`.

## Main results

* `Cslib.Circuits.Prefix.W_split_depth_one`, `Cslib.Circuits.Prefix.W_split_depth_two`: subadditive
  splitting laws for direct (`depth + 1`) and deeper (`depth + 2`) `mul`-subtree extractions.
* `Cslib.Circuits.Prefix.vStar_recurrence`: inhomogeneous order-`k` linear recurrence for
  `vStar k D`.

## References

* [I. S. Sergeev, *A Note on the Depth of Optimal Fanout-Bounded Prefix
  Circuits*][Sergeev2025PrefixDepth]
-/

public section

namespace Cslib.Circuits.Prefix

/-- Real segment-width upper bound `V_k(d, h)` with base `(3 / 2) ^ d` at `h = 0`. -/
@[expose] noncomputable def V (k : ℕ) : ℕ → ℕ → ℝ
  | d, 0 => (3 / 2 : ℝ) ^ d
  | 0, _ + 1 => 1
  | d + 1, h + 1 =>
      let l := min (d + 1) (k - 1)
      (∑ i ∈ Finset.Ico 1 l, V k (d + 1 - i) h) + 2 * V k (d + 1 - l) h

/-- At output budget `h = 0`, `V k d 0 = (3 / 2) ^ d`. -/
theorem V_zero_right (k d : ℕ) : V k d 0 = (3 / 2 : ℝ) ^ d := by
  cases d <;> rfl

private theorem V_zero_left (k h : ℕ) : V k 0 h = 1 := by
  cases h <;> simp only [V, pow_zero]

/-- Unfolds `V k d (h + 1)` for `d ≠ 0` once its window `min d (k - 1)` is known. -/
private theorem V_succ_eq {k d l : ℕ} (hd : d ≠ 0) (hl : min d (k - 1) = l) (h : ℕ) :
    V k d (h + 1) = (∑ i ∈ Finset.Ico 1 l, V k (d - i) h) + 2 * V k (d - l) h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  subst hl
  rfl

private theorem V_one_le (k d h : ℕ) : (1 : ℝ) ≤ V k d h := by
  induction h generalizing d with
  | zero => exact V_zero_right k d ▸ one_le_pow₀ (by norm_num)
  | succ h ih =>
    cases d with
    | zero => rw [V_zero_left]
    | succ d =>
      rw [V_succ_eq d.add_one_ne_zero rfl]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.Ico 1 (min (d + 1) (k - 1))) =>
        zero_le_one.trans (ih (d + 1 - i)), ih (d + 1 - min (d + 1) (k - 1))]

/-- `V k d h` is nonnegative for all `k, d, h`. -/
theorem V_nonneg (k d h : ℕ) : (0 : ℝ) ≤ V k d h :=
  zero_le_one.trans (V_one_le k d h)

/-- Root-budgeted segment bound `W k r d h` for a root with fanout budget `r`. -/
@[expose] noncomputable def W (k r d : ℕ) : ℕ → ℝ
  | 0 => (3 / 2 : ℝ) ^ d
  | h + 1 =>
      if r = 0 then 0
      else if r = 1 then V k d h
      else if d = 0 then 1
      else
        let l := min d (r - 1)
        (∑ i ∈ Finset.Ico 1 l, V k (d - i) h) + 2 * V k (d - l) h

/-- Unfolds `W k r d (h + 1)` for `2 ≤ r` and `d ≠ 0` once its window `min d (r - 1)` is known. -/
private theorem W_succ_eq {k r d l : ℕ} (hr : 2 ≤ r) (hd : d ≠ 0) (hl : min d (r - 1) = l)
    (h : ℕ) : W k r d (h + 1) = (∑ i ∈ Finset.Ico 1 l, V k (d - i) h) + 2 * V k (d - l) h := by
  subst hl
  simp only [W, (Nat.zero_lt_of_lt hr).ne', (show 1 < r from hr).ne', hd, ↓reduceIte]

/-- At full root budget `r = k ≥ 2`, `W k k d h` coincides with `V k d h`. -/
theorem W_eq_V {k : ℕ} (hk : 2 ≤ k) (d h : ℕ) : W k k d h = V k d h := by
  cases h with
  | zero => rw [W, V_zero_right]
  | succ h =>
    cases d with
    | zero => simp only [W, (Nat.zero_lt_of_lt hk).ne', (show 1 < k from hk).ne', ↓reduceIte,
        V_zero_left]
    | succ d => rw [W_succ_eq hk d.add_one_ne_zero rfl, V_succ_eq d.add_one_ne_zero rfl]

/-- For positive root budget `r ≥ 1`, `1 ≤ W k r d h`. -/
theorem W_one_le {k r : ℕ} (hr : 1 ≤ r) (d h : ℕ) : (1 : ℝ) ≤ W k r d h := by
  cases h with
  | zero => exact one_le_pow₀ (by norm_num)
  | succ h =>
    obtain rfl | hr2 := hr.eq_or_lt
    · simpa only [W, one_ne_zero, ↓reduceIte] using V_one_le k d h
    obtain rfl | hd := Nat.eq_zero_or_pos d
    · simp only [W, (Nat.zero_lt_of_lt hr2).ne', hr2.ne', ↓reduceIte, le_rfl]
    rw [W_succ_eq hr2 hd.ne' rfl]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.Ico 1 (min d (r - 1))) =>
      V_nonneg k (d - i) h, V_one_le k (d - min d (r - 1)) h]

/-- Splitting off a direct child subtree at depth `1` satisfies
`W k (r - 1) d (h + 1) + V k d h = W k r (d + 1) (h + 1)`. -/
theorem W_split_depth_one {k r d h : ℕ} (hr : 2 ≤ r) :
    W k (r - 1) d (h + 1) + V k d h = W k r (d + 1) (h + 1) := by
  obtain ⟨hr0, hr1⟩ : r ≠ 0 ∧ r ≠ 1 := by omega
  obtain rfl | hr3 : r = 2 ∨ 3 ≤ r := by omega
  · simp only [W, Nat.add_sub_cancel, ↓reduceIte, hr0, hr1, Nat.succ_ne_zero,
      Nat.min_eq_right (Nat.succ_pos d), Finset.Ico_self, Finset.sum_empty, zero_add]
    ring
  · obtain ⟨u, rfl⟩ : ∃ u, r = u + 3 := ⟨r - 3, by omega⟩
    cases d with
    | zero => norm_num [W, Nat.succ_ne_zero, V_zero_left]
    | succ m =>
      set l := min (m + 1) (u + 1)
      have hl : 1 ≤ l := by omega
      rw [W_succ_eq (r := u + 3 - 1) (Nat.le_add_left 2 u) m.add_one_ne_zero (rfl : _ = l),
        W_succ_eq hr m.succ.add_one_ne_zero (Nat.add_min_add_right (m + 1) (u + 1) 1),
        Nat.succ_sub_succ_eq_sub (m + 1) l, sum_Ico_one_succ_shift hl (m + 1) (fun x => V k x h)]
      ring

private theorem W_one_left {k r : ℕ} (hr : 2 ≤ r) (h : ℕ) : W k r 1 (h + 1) = 2 := by
  rw [W_succ_eq hr one_ne_zero (Nat.min_eq_left (by omega)), Finset.Ico_self, Finset.sum_empty,
    zero_add, Nat.sub_self, V_zero_left, mul_one]

/-- A pair of consecutive depths is either the initial pair, a pair for `V`, or
the sum of two earlier pairs. Transfer any property closed under this addition. -/
private theorem W_pair {k : ℕ} (P : (ℕ → ℝ) → (ℕ → ℝ) → Prop)
    (init : P (fun _ => 1) (fun _ => 2))
    (add : ∀ a b c d, P a b → P c d → P (a + c) (b + d))
    (step : ∀ n, P (V k n) (V k (n + 1))) {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    P (fun h => W k r d (h + 1)) (fun h => W k r (d + 1) (h + 1)) := by
  induction d generalizing r with
  | zero =>
    obtain rfl | hr2 := hr.eq_or_lt
    · exact step 0
    have h0 : (fun h => W k r 0 (h + 1)) = fun _ => (1 : ℝ) := by
      funext h
      simp [W, hr2.ne', (Nat.zero_lt_of_lt hr2).ne']
    rwa [h0, funext (W_one_left (k := k) hr2)]
  | succ d ih =>
    obtain rfl | hr2 := hr.eq_or_lt
    · exact step (d + 1)
    have split (n : ℕ) : (fun h => W k r (n + 1) (h + 1)) =
        (fun h => W k (r - 1) n (h + 1)) + V k n :=
      funext fun _ => (W_split_depth_one hr2).symm
    rw [split d, split (d + 1)]
    exact add _ _ _ _ (ih (by omega : 1 ≤ r - 1)) (step d)

private theorem V_ratios {k : ℕ} (hk : 2 ≤ k) (d h : ℕ) :
    3 * V k d h ≤ 2 * V k (d + 1) h ∧ V k (d + 1) h ≤ 2 * V k d h := by
  induction h generalizing d with
  | zero =>
    rw [V_zero_right, V_zero_right, pow_succ]
    constructor <;> linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) d]
  | succ h ih =>
    rw [← W_eq_V hk d (h + 1), ← W_eq_V hk (d + 1) (h + 1)]
    refine W_pair (fun x y => 3 * x h ≤ 2 * y h ∧ y h ≤ 2 * x h) (by norm_num)
      ?_ ih (by omega : 1 ≤ k) d
    rintro a b c e ⟨ha, hb⟩ ⟨hc, he⟩
    simp only [Pi.add_apply]
    constructor <;> linarith

/-- `W k r d h` is monotone in the interval-tree depth `d`. -/
theorem W_mono_left (k : ℕ) :
    ∀ r d h : ℕ, W k r d h ≤ W k r (d + 1) h := by
  intro r d h
  cases h with
  | zero => simpa only [W] using pow_le_pow_right₀ (by norm_num) d.le_succ
  | succ h =>
    obtain rfl | hr := Nat.eq_zero_or_pos r
    · simp [W]
    refine W_pair (fun x y => x h ≤ y h) (by norm_num)
      (fun _ _ _ _ ha hb => add_le_add ha hb) ?_ hr d
    intro n
    by_cases hk : 2 ≤ k
    · linarith only [(V_ratios hk n h).1, V_nonneg k n h]
    induction h generalizing n with
    | zero => simpa only [V_zero_right] using pow_le_pow_right₀ (by norm_num) n.le_succ
    | succ h ih =>
      cases n with
      | zero => exact (V_zero_left _ _).trans_le (V_one_le _ _ _)
      | succ n =>
        simp only [V, show k - 1 = 0 by omega, Nat.min_zero, Nat.sub_zero,
          Finset.Ico_eq_empty_of_le (Nat.zero_le _), Finset.sum_empty, zero_add]
        exact mul_le_mul_of_nonneg_left (ih _) (by norm_num)

private theorem two_mul_V_le_W {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (d h : ℕ) :
    2 * V k d h ≤ W k r (d + 1) (h + 1) := by
  induction d generalizing r with
  | zero => rw [W_one_left hr, V_zero_left, mul_one]
  | succ d ih =>
    rw [← W_split_depth_one hr, two_mul]
    obtain rfl | hr3 := hr.eq_or_lt
    · exact le_rfl
    exact add_le_add ((V_ratios hk d h).2.trans (ih (by omega : 2 ≤ r - 1))) le_rfl

private theorem W_step_ineq {k r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (d h : ℕ) :
    W k r (d + 1) (h + 1) + 2 * W k r d (h + 2) ≤ 2 * W k r (d + 1) (h + 2) := by
  have hk2 : 2 ≤ k := by omega
  refine W_pair (fun x y => y h + 2 * x (h + 1) ≤ 2 * y (h + 1)) (by norm_num)
    ?_ ?_ hr d
  · intro a b c e hab hce
    simp only [Pi.add_apply]
    linarith
  intro n
  cases h with
  | zero =>
    cases n with
    | zero =>
      rw [V_zero_right, V_zero_left, ← W_eq_V hk2 1 1, W_one_left hk2]
      norm_num
    | succ n =>
      have hratio := (V_ratios hk2 (n + 1) 1).1
      have hsum := W_split_depth_one (k := k) (d := n + 1) (h := 0) hk2
      rw [W_eq_V hk2] at hsum
      have hpart := two_mul_V_le_W hk2 (by omega : 2 ≤ k - 1) n 0
      simp only [V_zero_right, pow_succ] at hsum hpart ⊢
      linarith only [hsum, hpart, hratio, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) n]
  | succ h => simpa only [W_eq_V hk2] using W_step_ineq hk (by omega : 1 ≤ k) n h
termination_by h

/-- A subtree reached after at least two steps fits alongside the left part even when
the latter retains the full root allowance `r`. This allowance need not be at most `k`. -/
theorem W_split_depth_two {k r d h : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    W k r d (h + 2) + V k d h ≤ W k r (d + 1) (h + 2) := by
  linarith only [two_mul_V_le_W (by omega : 2 ≤ k) hr d h, W_step_ineq hk (by omega : 1 ≤ r) d h]

/-- Diagonal sum `V_k*(D) = ∑_{d=0}^D V_k(d, D - d)` bounding circuit width for `k ≥ 2`. -/
@[expose] noncomputable def vStar (k D : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (D + 1), V k d (D - d)

/-- Inhomogeneous order-`k` linear recurrence for `vStar k D` when `3 ≤ k ≤ D`. -/
theorem vStar_recurrence {k D : ℕ} (hk : 3 ≤ k) (hD : k ≤ D) :
    vStar k D =
      (∑ i ∈ Finset.Ico 2 k, vStar k (D - i)) +
        2 * vStar k (D - k) + (3 / 2 : ℝ) ^ D + ((k - 1 : ℕ) : ℝ) := by
  unfold vStar
  rw [diagSum_recurrence (by omega) hD (V k) (V_zero_left k) (fun _ _ => rfl), V_zero_right]


end Cslib.Circuits.Prefix
