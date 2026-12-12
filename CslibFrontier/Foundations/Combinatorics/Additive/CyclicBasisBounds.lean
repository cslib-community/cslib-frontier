/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Combinatorics.Additive.CyclicBasis
import CslibFrontier.Foundations.Combinatorics.Additive.CyclicLabels
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-!
# Cyclic bases near the counting bound

These are original bounds. A set of `d` residues has at most `(d + k - 1).choose k` sums
of `k` terms with repetition. For fixed `k` the leading coefficient in this count is `1/k!`.

## Main results

* `Cslib.CyclicBasis.exists_basis` loses a factor of at most `16 k (⌊log₂ k⌋ + 2)` in
  the leading coefficient, for every positive order `k`.
* `Cslib.CyclicBasis.exists_triple_basis` gives the sharper leading coefficient `5/54`
  at order three.

The group order may be chosen for each size budget. Using the nonzero elements of the
basis as directed jumps gives a circulant network of outdegree at most `d` and diameter
at most `k`. A zero summand simply omits a jump. All statements use the sumset formulation.
-/

open scoped Pointwise

namespace Cslib.CyclicBasis

/-- If a relative loss is at most `1 / (2k)`, raising to the `k`th power loses at most
a factor of two. -/
private theorem pow_le_twice {x y k : ℕ} (hk : 0 < k) (hxy : x ≤ y)
    (hgap : 2 * ((y - x) * k) ≤ y) : y ^ k ≤ 2 * x ^ k := by
  have h := (le_abs_self _).trans (abs_pow_sub_pow_le (y : ℤ) (x : ℤ) k)
  rw [abs_of_nonneg (show 0 ≤ (y : ℤ) - x by omega), ← Nat.cast_sub hxy,
    abs_of_nonneg (Int.natCast_nonneg y), abs_of_nonneg (Int.natCast_nonneg x),
    max_eq_left (by omega), sub_le_iff_le_add] at h
  have hle : y ^ k ≤ (y - x) * k * y ^ (k - 1) + x ^ k := by exact_mod_cast h
  have hmul := Nat.mul_le_mul_right (y ^ (k - 1)) hgap
  rw [mul_assoc 2, mul_pow_sub_one hk.ne'] at hmul
  omega

/-- With `8k²L` initial labels and `3kL` translates for `L = ⌊log₂ k⌋ + 2`, the `k`th power
of their total count is at most `16kL` times the counting benchmark `k! m`. -/
private theorem exists_parameters (k : ℕ) (hk : 0 < k) :
    ∃ r m t : ℕ, 0 < m ∧ m ≤ r.choose (k - 1) ∧ m < 2 ^ t ∧
      (r + t) ^ k ≤ 16 * k * (Nat.log 2 k + 2) * k.factorial * m := by
  let L := Nat.log 2 k + 2
  let r := 8 * k ^ 2 * L
  let t := 3 * (k * L)
  have hL : 0 < L := Nat.succ_pos _
  have hkr : k ≤ r := (Nat.le_self_pow (by decide : 2 ≠ 0) k).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans (Nat.le_mul_of_pos_right _ hL))
  refine ⟨r, r.choose (k - 1), t, Nat.choose_pos (by omega), le_rfl, ?_, ?_⟩
  · have hk' : k ≤ 2 ^ (L - 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
    have hL' : L ≤ 2 ^ (L - 1) := by
      have h : L - 1 < 2 ^ (L - 1) := Nat.lt_two_pow_self
      omega
    have hr : r ≤ 2 ^ (3 * L) := calc
      r ≤ 8 * (2 ^ (L - 1)) ^ 2 * 2 ^ (L - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk' _)) hL'
      _ = (2 * 2 ^ (L - 1)) ^ 3 := by ring
      _ = 2 ^ (3 * L) := by rw [mul_pow_sub_one hL.ne', ← pow_mul, mul_comm L]
    calc
      r.choose (k - 1) ≤ r ^ (k - 1) := Nat.choose_le_pow ..
      _ ≤ (2 ^ (3 * L)) ^ (k - 1) := Nat.pow_le_pow_left hr _
      _ < 2 ^ t := by
        unfold t
        rw [← pow_mul, mul_comm k L, ← mul_assoc]
        exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  · have hgap : 2 * ((r + t - (r - k)) * k) ≤ r + t := by
      have hmul := Nat.le_mul_of_pos_right k hL
      have hd : r + t - (r - k) ≤ 4 * (k * L) := by
        unfold t
        omega
      calc
        _ ≤ 2 * (4 * (k * L) * k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)
        _ = r := by
          unfold r
          ring
        _ ≤ _ := Nat.le_add_right ..
    have hdesc : (r - k) ^ (k - 1) ≤ (k - 1).factorial * r.choose (k - 1) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact (Nat.pow_le_pow_left (show r - k ≤ r + 1 - (k - 1) by omega) _).trans
        (Nat.pow_sub_le_descFactorial ..)
    have hfac := Nat.factorial_succ (k - 1)
    rw [Nat.sub_add_cancel hk] at hfac
    calc
      (r + t) ^ k ≤ 2 * (r - k) ^ k := pow_le_twice hk (by omega) hgap
      _ = 2 * ((r - k) ^ (k - 1) * (r - k)) := by rw [pow_sub_one_mul hk.ne']
      _ ≤ 2 * (((k - 1).factorial * r.choose (k - 1)) * r) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hdesc (Nat.sub_le ..))
      _ = 16 * k * (Nat.log 2 k + 2) * k.factorial * r.choose (k - 1) := by
        rw [hfac]
        unfold r L
        ring

/-- Every positive order admits cyclic bases within a logarithmic times linear factor
of the leading term of the multiset count. The additive loss `C` may depend on `k` alone.
The conclusion concerns every sufficiently large budget, including budgets between
successive moduli of the construction. -/
public theorem exists_basis (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ d ≥ C, ∃ n : ℕ, 0 < n ∧
      (d - C) ^ k ≤ 16 * k * (Nat.log 2 k + 2) * k.factorial * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ ∀ z, z ∈ k • A := by
  obtain ⟨r, m, t, hm, hchoose, ht, hratio⟩ := exists_parameters k hk
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨a, ha⟩ := exists_labels (G := ZMod m) (r := r) (k := k - 1) (t := t)
    (by rwa [ZMod.card]) (by rwa [ZMod.card])
  rw [Nat.sub_add_cancel hk] at ha
  obtain ⟨C, hC⟩ := lift_labels a ha
  refine ⟨C, fun d hd => ?_⟩
  obtain ⟨n, hn, hbound, hA⟩ := hC d hd
  refine ⟨n, hn, Nat.le_of_mul_le_mul_left ?_ hm, hA⟩
  exact hbound.trans ((Nat.mul_le_mul_right n hratio).trans (by
    apply le_of_eq
    ac_rfl))


private theorem triple_labels :
    ∃ a : Fin 6 → ZMod 20, ∀ z : ZMod 20, ∃ s : Finset (Fin 6),
      s.card = 3 ∧ ∑ i ∈ s, a i = z := by
  let a : Fin 6 → ZMod 20 := ![0, 1, 2, 4, 7, 13]
  let T : Fin 20 → Finset (Fin 6) :=
    ![{0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {0, 1, 2}, {3, 4, 5},
      {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 4}, {0, 2, 4},
      {1, 2, 4}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4}, {0, 1, 5},
      {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}, {2, 3, 5}]
  have h : ∀ z : ZMod 20, (T z).card = 3 ∧ ∑ i ∈ T z, a i = z := by
    unfold T a
    decide +kernel
  exact ⟨a, fun z => ⟨T z, h z⟩⟩

/-- The twenty triples of six labels give all residues modulo twenty. Lifting this
cover yields a cyclic triple basis with leading coefficient `20 / 6³ = 5 / 54`. -/
public theorem exists_triple_basis :
    ∃ C : ℕ, ∀ d ≥ C, ∃ n : ℕ, 0 < n ∧ 5 * (d - C) ^ 3 ≤ 54 * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ ∀ z, z ∈ 3 • A := by
  obtain ⟨a, ha⟩ := triple_labels
  obtain ⟨C, hC⟩ := lift_labels a ha
  refine ⟨C, fun d hd => ?_⟩
  obtain ⟨n, hn, hbound, hA⟩ := hC d hd
  rw [show (6 : ℕ) ^ 3 = 216 by decide] at hbound
  exact ⟨n, hn, by omega, hA⟩

end Cslib.CyclicBasis
