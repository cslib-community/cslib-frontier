/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Kraft criterion for local inequality partitions

In a rectangle partition of inequality, write `A i` and `B i` for the witnesses available at
row and column `i`. The unique-witness requirement is exactly the 1-cross condition
`#(A i ∩ B j) = if i = j then 0 else 1`. The ambient type of witnesses may be infinite.

For a candidate exponential base `b ≥ 1`, set `d i = #(A i) + #(B i)`. The Kraft sum
is `∑ i, b ^ (-(d i : ℝ) / 2)`. This sees the two local loads symbol by symbol, so
the sum can exceed one even when the maximum load gives no improvement.

## Main results

* `exists_one_cross_of_one_lt_kraft` converts an irregular system of Kraft sum greater than
  one into systems beating the candidate exponential base with arbitrarily large, uniform
  loads, equal on every row and column.
* `one_cross_card_le_pow_iff_kraft` characterizes all upper bounds on the exponential base
  by a Kraft inequality using the sum of the row and column loads of each symbol.

These are original results. Compare words at their first difference. This multiplies
Kraft sums and adds loads. In the resulting system there are only quadratically many
pairs of loads as a function of word length, so some class of equal loads still has Kraft
sum above one. Pairing that class with its transpose balances the two loads exactly.
-/

public section

namespace Cslib.Communication.Nondeterministic

open Finset Filter

universe u v

variable {X Y : Type u} {κ ι : Type v} [Fintype X]
  {A B : X → Finset κ}

/-- At the second coordinate tag each witness with the common first symbol. -/
private noncomputable def firstDiff (A : X → Finset κ) (C : Y → Finset ι) (p : X × Y) :
    Finset (κ ⊕ Fin (Fintype.card X) × ι) :=
  (A p.1).disjSum ({Fintype.equivFin X p.1} ×ˢ C p.2)

private theorem card_firstDiff (A : X → Finset κ) (C : Y → Finset ι) (p : X × Y) :
    #(firstDiff A C p) = #(A p.1) + #(C p.2) := by
  simp [firstDiff]

variable [DecidableEq X] [DecidableEq κ]

private theorem one_cross_firstDiff [DecidableEq Y] [DecidableEq ι] {C D : Y → Finset ι}
    (h : ∀ i j, #(A i ∩ B j) = if i = j then 0 else 1)
    (g : ∀ i j, #(C i ∩ D j) = if i = j then 0 else 1) (p q : X × Y) :
    #(firstDiff A C p ∩ firstDiff B D q) = if p = q then 0 else 1 := by
  rw [← card_toLeft_add_card_toRight, toLeft_inter, toRight_inter]
  simp only [firstDiff, toLeft_disjSum, toRight_disjSum, product_inter_product,
    card_product, h, g, inter_singleton, mem_singleton, Equiv.apply_eq_iff_eq]
  by_cases hp : p.1 = q.1 <;> simp [hp, Ne.symm, Prod.ext_iff]

/-- Amplification by words of positive length, with both loads growing at most linearly. -/
private theorem exists_one_cross_power
    (h : ∀ i j, #(A i ∩ B j) = if i = j then 0 else 1)
    {d : ℕ} (hd : ∀ i, 1 ≤ #(A i) + #(B i) ∧ #(A i) + #(B i) < d)
    (r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Y : Type u) (ι : Type v) (_ : Fintype Y) (_ : DecidableEq Y) (_ : DecidableEq ι)
        (C D : Y → Finset ι),
      (∀ i j, #(C i ∩ D j) = if i = j then 0 else 1) ∧
      (∀ i, k ≤ #(C i) + #(D i) ∧ #(C i) + #(D i) < k * d) ∧
      ∑ i, r ^ (#(C i) + #(D i)) = (∑ i, r ^ (#(A i) + #(B i))) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨X, κ, inferInstance, inferInstance, inferInstance, A, B, h,
      by simpa only [one_mul] using hd, (pow_one _).symm⟩
  | succ k _ ih =>
    obtain ⟨Y, ι, _, _, _, C, D, g, hg, he⟩ := ih
    refine ⟨X × Y, _, inferInstance, inferInstance, inferInstance,
      firstDiff A C, firstDiff B D, one_cross_firstDiff h g, ?_, ?_⟩
    · intro p
      rw [card_firstDiff, card_firstDiff, Nat.succ_mul]
      have := hd p.1
      have := hg p.2
      omega
    · rw [pow_succ', ← he, Fintype.sum_prod_type, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [card_firstDiff, card_firstDiff, ← pow_add, add_add_add_comm]

/-- One load class has too much weight. Pair it with its transpose to balance both sides. -/
private theorem exists_balanced_of_sq_lt_sum {b : ℝ} (hb : 0 < b)
    (h : ∀ i j, #(A i ∩ B j) = if i = j then 0 else 1)
    {d k : ℕ} (hd : ∀ i, k ≤ #(A i) + #(B i) ∧ #(A i) + #(B i) < d)
    (hz : (d : ℝ) ^ 2 < ∑ i, (√b)⁻¹ ^ (#(A i) + #(B i))) :
    ∃ n ≥ k, ∃ (Y : Type u) (ι : Type v) (_ : Fintype Y) (_ : DecidableEq Y)
        (_ : DecidableEq ι) (C D : Y → Finset ι),
      (∀ i j, #(C i ∩ D j) = if i = j then 0 else 1) ∧
      (∀ i, #(C i) = n ∧ #(D i) = n) ∧ b ^ n < (Fintype.card Y : ℝ) := by
  let load (i : X) := (#(A i), #(B i))
  let t := range d ×ˢ range d
  have ht : ∀ i ∈ (univ : Finset X), load i ∈ t := by
    intro i _
    have := (hd i).2
    simp only [t, load, mem_product, mem_range]
    omega
  have hz' : ∑ _ ∈ t, (1 : ℝ) <
      ∑ l ∈ t, ∑ i with load i = l, (√b)⁻¹ ^ (#(A i) + #(B i)) := by
    rw [sum_fiberwise_of_maps_to ht]
    simpa [t, sq] using hz
  obtain ⟨⟨a, c⟩, _, hs⟩ := exists_lt_of_sum_lt hz'
  let s := univ.filter fun i => load i = (a, c)
  have he (i : s) : #(A i) = a ∧ #(B i) = c :=
    Prod.mk.inj (mem_filter.mp i.property).2
  have hw : 1 < (#s : ℝ) * (√b)⁻¹ ^ (a + c) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine hs.trans_eq (sum_congr rfl fun i hi => ?_)
    rw [(he ⟨i, hi⟩).1, (he ⟨i, hi⟩).2]
  have hh (i j : s) : #(A i ∩ B j) = if i = j then 0 else 1 := by
    simp only [h, Subtype.val_inj]
  have hg (i j : s) : #(B i ∩ A j) = if i = j then 0 else 1 := by
    simpa only [inter_comm, eq_comm] using hh j i
  rw [inv_pow, ← div_eq_mul_inv, one_lt_div (by positivity)] at hw
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.cast_pos.mp ((pow_pos (Real.sqrt_pos.mpr hb) _).trans hw))
  have hn : k ≤ a + c := by
    rw [← (he ⟨i, hi⟩).1, ← (he ⟨i, hi⟩).2]
    exact (hd i).1
  refine ⟨a + c, hn, s × s, _, inferInstance, inferInstance, inferInstance,
    firstDiff (fun i : s => A i) (fun i : s => B i),
    firstDiff (fun i : s => B i) (fun i : s => A i),
    one_cross_firstDiff hh hg, ?_, ?_⟩
  · intro p
    rw [card_firstDiff, card_firstDiff, (he p.1).1, (he p.1).2, (he p.2).1, (he p.2).2,
      add_comm c]
    exact ⟨rfl, rfl⟩
  · rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, ← sq, ← Real.sq_sqrt hb.le,
      pow_right_comm]
    exact pow_lt_pow_left₀ hw (by positivity) (by decide)

private theorem weight_eq {b : ℝ} (hb : 0 ≤ b) (a c : ℕ) :
    b ^ (-((a : ℝ) + c) / 2) = (√b)⁻¹ ^ (a + c) := by
  rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hb, ← Real.rpow_neg hb, Nat.cast_add]
  congr 1
  ring

/-- A single irregular 1-cross system can certify a lower bound on the exponential base.
If its Kraft sum at `b` exceeds one, then for arbitrarily large `n` there is a 1-cross
system with more than `b ^ n` symbols and **both** loads exactly `n` on every symbol. -/
theorem exists_one_cross_of_one_lt_kraft {b : ℝ} (hb : 0 < b)
    (h : ∀ i j, #(A i ∩ B j) = if i = j then 0 else 1)
    (hz : 1 < ∑ i, b ^ (-((#(A i) : ℝ) + #(B i)) / 2)) (N : ℕ) :
    ∃ n > N, ∃ (Y : Type u) (ι : Type v) (_ : Fintype Y) (_ : DecidableEq Y)
        (_ : DecidableEq ι) (C D : Y → Finset ι),
      (∀ i j, #(C i ∩ D j) = if i = j then 0 else 1) ∧
      (∀ i, #(C i) = n ∧ #(D i) = n) ∧ b ^ n < (Fintype.card Y : ℝ) := by
  let d := (univ.sup fun i => #(A i) + #(B i)) + 1
  simp only [weight_eq hb.le] at hz
  have hd (i : X) : 1 ≤ #(A i) + #(B i) ∧ #(A i) + #(B i) < d := by
    refine ⟨?_, Nat.lt_succ_of_le (le_sup (f := fun j => #(A j) + #(B j)) (mem_univ i))⟩
    by_contra! hzero
    have hall (j : X) : j = i := by
      by_contra hji
      have hle := card_le_card (inter_subset_left : A i ∩ B j ⊆ A i)
      rw [h, ite_eq_right (Ne.symm hji)] at hle
      omega
    rw [sum_eq_single i (fun j _ hj => (hj (hall j)).elim) (by simp),
      show #(A i) + #(B i) = 0 by omega, pow_zero] at hz
    exact lt_irrefl _ hz
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 2 hz).mul_const ((d : ℝ) ^ 2)
  obtain ⟨k, hk, hlt⟩ := ((eventually_gt_atTop N).and
    (ht.eventually (gt_mem_nhds (by simp : (0 : ℝ) * (d : ℝ) ^ 2 < 1)))).exists
  rw [div_mul_eq_mul_div, div_lt_one (pow_pos (zero_lt_one.trans hz) k),
    ← mul_pow, ← Nat.cast_mul] at hlt
  obtain ⟨Y, ι, _, _, _, C, D, g, hg, he⟩ := exists_one_cross_power h hd (√b)⁻¹
    (Nat.zero_lt_of_lt hk)
  obtain ⟨n, hn, H⟩ := exists_balanced_of_sq_lt_sum hb g hg (hlt.trans_eq he.symm)
  exact ⟨n, hk.trans_le hn, H⟩

/-- A base `b ≥ 1` bounds the cardinality of every 1-cross system of row and column
loads at most `n` by `b ^ n` for all `n` if and only if every finite system satisfies
the Kraft inequality with exponent minus half the sum of the two loads. -/
theorem one_cross_card_le_pow_iff_kraft {b : ℝ} (hb : 1 ≤ b) :
    (∀ (X : Type u) (κ : Type v) [Fintype X] [DecidableEq X] [DecidableEq κ]
        (A B : X → Finset κ), (∀ i j, #(A i ∩ B j) = if i = j then 0 else 1) →
        ∀ n : ℕ, (∀ i, #(A i) ≤ n ∧ #(B i) ≤ n) → (Fintype.card X : ℝ) ≤ b ^ n) ↔
      (∀ (X : Type u) (κ : Type v) [Fintype X] [DecidableEq X] [DecidableEq κ]
        (A B : X → Finset κ), (∀ i j, #(A i ∩ B j) = if i = j then 0 else 1) →
        ∑ i, b ^ (-((#(A i) : ℝ) + #(B i)) / 2) ≤ 1) := by
  have hb' := zero_lt_one.trans_le hb
  constructor
  · intro h X κ _ _ _ A B g
    by_contra! hz
    obtain ⟨n, _, Y, ι, _, _, _, C, D, hCD, he, hgt⟩ :=
      exists_one_cross_of_one_lt_kraft hb' g hz 0
    exact hgt.not_ge (h Y ι C D hCD n fun i => ⟨(he i).1.le, (he i).2.le⟩)
  · intro h X κ _ _ _ A B g n hd
    have hw : (Fintype.card X : ℝ) * (b ^ n)⁻¹ ≤ 1 := by
      refine le_trans ?_ (h X κ A B g)
      rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun i _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_neg hb'.le]
      apply Real.rpow_le_rpow_of_exponent_le hb
      linarith only [Nat.cast_le (α := ℝ) |>.mpr (hd i).1,
        Nat.cast_le (α := ℝ) |>.mpr (hd i).2]
    rwa [← div_eq_mul_inv, div_le_one (pow_pos hb' n)] at hw

end Cslib.Communication.Nondeterministic
