/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card

import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.BinaryRootGaps
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.HammingAndRepetition
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Lloyd
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.LloydRoots
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Perfect-Code Elimination (`q = 2, e ≥ 2, n ≥ 2e + 2`)

This module completes the binary half of the Tietäväinen–van Lint–Zinoviev–Leontiev theorem:
over any binary alphabet `|α| = 2`, the only `e`-perfect code with `e ≥ 2` and `n ≥ 2e + 2` has
binary Golay parameters `(n, e) = (23, 3)` and cardinality `2^12`
(`binary_perfectCode_classification`).

## Main results

* `Cslib.Code.TietavainenGolay.binary_perfectCode_classification`: complete elimination of all
  nontrivial non-repetition binary perfect codes except `(23, 2, 3)`.

## Implementation notes

* `binary_oddPart_pigeonhole` forces an extreme-root ratio `2^k * x₀ ≤ x_{e-1}` whenever the odd
  part of `e!` is strictly smaller than `∏_{i < e} (2(i / k) + 1)`.
* Combined with `binary_root_centered_bound` and `binary_roots_gaps_and_n_ge` (`6e + 5 ≤ n` for
  `e ≥ 4`), `k = 2` reduces `4 ≤ e ≤ 7` to four candidate pairs checked by odd-part factorization,
  while `k = 3` (`primeToPart2_fac_lt_div3`) directly eliminates all `e ≥ 8`.
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

universe u

/-! ### Odd-Part Pigeonhole Ratio Bound -/

section OddPartPigeonhole

private lemma list_count_map_finRange {e : ℕ} (f : Fin e → ℕ) (v : ℕ) :
    ((List.finRange e).map f).count v = (univ.filter fun i : Fin e => f i = v).card := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [List.finRange_succ, List.map_cons, List.count_cons, List.map_map,
      Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter, ih (f ∘ Fin.succ)]
    by_cases h0 : f 0 = v
    · simp [h0, add_comm]
    · simp [h0]

private lemma binary_oddPart_pigeonhole {e k : ℕ} (he : 2 ≤ e) (hk : 1 ≤ k)
    {x : Fin e → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ i : Fin e, 1 ≤ x i)
    (hprod : (∏ i : Fin e, primeToPartAux 2 (x i)) = primeToPartAux 2 e.factorial)
    (hlt : primeToPartAux 2 e.factorial < ∏ i ∈ range e, (2 * (i / k) + 1)) :
    2 ^ k * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩ := by
  let a : Fin e → ℕ := fun i => primeToPartAux 2 (x i)
  have hx_ne0 : ∀ i : Fin e, x i ≠ 0 := by
    intro i
    have hxi := hx_pos i
    omega
  have ha_odd : ∀ i : Fin e, 1 ≤ a i ∧ ¬ 2 ∣ a i := fun i =>
    ⟨primeToPart_pos (hx_ne0 i), not_dvd_primeToPart (by omega) (hx_ne0 i)⟩
  -- Sorting the odd parts `a i` shows some fiber has cardinality at least `k + 1`.
  have hex_fiber : ∃ v : ℕ, k + 1 ≤ (univ.filter fun i : Fin e => a i = v).card := by
    by_contra hall
    push Not at hall
    let L : List ℕ := ((List.finRange e).map a).mergeSort (fun u v => decide (u ≤ v))
    have hL_len : L.length = e := by simp [L]
    have hL_perm : L.Perm ((List.finRange e).map a) := List.mergeSort_perm _ _
    have hL_sorted_b : L.Pairwise (fun u v => decide (u ≤ v) = true) :=
      List.pairwise_mergeSort (le := fun u v => decide (u ≤ v))
        (fun u v w h1 h2 => by
          rw [decide_eq_true_eq] at h1 h2 ⊢
          exact le_trans h1 h2)
        (fun u v => by
          rw [Bool.or_eq_true]
          rcases le_total u v with h | h
          · exact Or.inl (decide_eq_true h)
          · exact Or.inr (decide_eq_true h)) _
    have hL_sorted : L.Pairwise (· ≤ ·) := hL_sorted_b.imp fun h => decide_eq_true_eq.mp h
    have hL_prod : L.prod = primeToPartAux 2 e.factorial := by
      rw [hL_perm.prod_eq, ← Fin.prod_univ_def, hprod]
    let b : Fin e → ℕ := fun i => L[i.val]'(by omega)
    have hL_eq_b : L = (List.finRange e).map b := by
      apply List.ext_getElem (by simp [hL_len])
      intro idx h1 h2
      simp [b]
    have hb_mono : Monotone b := by
      intro i j hij
      rcases lt_or_eq_of_le hij with hlt' | rfl
      · exact List.pairwise_iff_getElem.mp hL_sorted i.val j.val (by omega) (by omega) hlt'
      · exact le_rfl
    have hb_odd : ∀ i : Fin e, 1 ≤ b i ∧ ¬ 2 ∣ b i := by
      intro i
      have hm : b i ∈ L := List.getElem_mem _
      rw [hL_perm.mem_iff, List.mem_map] at hm
      obtain ⟨j, _, hj⟩ := hm
      exact hj ▸ ha_odd j
    have hb_count : ∀ v : ℕ, (univ.filter fun i : Fin e => b i = v).card ≤ k := by
      intro v
      rw [← list_count_map_finRange b v, ← hL_eq_b, hL_perm.count_eq, list_count_map_finRange a v]
      have hv := hall v
      omega
    have hb_ge : ∀ i : Fin e, 2 * (i.val / k) + 1 ≤ b i := by
      intro i
      induction hn : i.val using Nat.strong_induction_on generalizing i with
      | ind m ih =>
        by_cases hmk : m < k
        · rw [Nat.div_eq_of_lt hmk]
          have h1 := (hb_odd i).left
          omega
        · let ip : Fin e := ⟨m - k, by omega⟩
          have hprev := ih (m - k) (by omega) ip rfl
          have hlt_b : b ip < b i := by
            by_contra hge
            have heq_b : b ip = b i := le_antisymm (hb_mono (show ip ≤ i by
              change m - k ≤ i.val
              omega)) (not_lt.mp hge)
            let seg : Finset (Fin e) :=
              univ.filter fun j => m - k ≤ j.val ∧ j.val < m + 1
            have hseg_sub : seg ⊆ univ.filter fun j : Fin e => b j = b i := by
              intro j hj
              rcases (Finset.mem_filter.mp hj).right with ⟨h1, h2⟩
              have hip_le : ip ≤ j := by
                change m - k ≤ j.val
                omega
              have hj_le : j ≤ i := by
                change j.val ≤ i.val
                omega
              have hle1 : b ip ≤ b j := hb_mono hip_le
              have hle2 : b j ≤ b i := hb_mono hj_le
              exact Finset.mem_filter.mpr ⟨mem_univ j, by omega⟩
            have hseg_card : seg.card = k + 1 := by
              have h1 := Fin.card_filter_val_Ico (n := e) (a := m - k) (b := m + 1) (by omega)
              change seg.card = m + 1 - (m - k) at h1
              omega
            have hle_k := (Finset.card_le_card hseg_sub).trans (hb_count (b i))
            omega
          have hodd1 := (hb_odd ip).right
          have hodd2 := (hb_odd i).right
          have hm_eq : m = (m - k) + k := by omega
          have hdiv : m / k = (m - k) / k + 1 := by
            conv_lhs => rw [hm_eq, Nat.add_div_right _ hk]
          omega
    have hprod_ge : ∏ i ∈ range e, (2 * (i / k) + 1) ≤ primeToPartAux 2 e.factorial := by
      rw [← hL_prod, hL_eq_b, ← Fin.prod_univ_def,
        ← Fin.prod_univ_eq_prod_range (fun i => 2 * (i / k) + 1) e]
      exact Finset.prod_le_prod fun i _ => hb_ge i
    omega
  -- Within a fiber of size `≥ k + 1`, the `2`-adic valuations span at least `k`.
  obtain ⟨v, hv_card⟩ := hex_fiber
  let F : Finset (Fin e) := univ.filter fun i => a i = v
  have hFcard : k + 1 ≤ F.card := hv_card
  let vals : Finset ℕ := F.image fun i => padicValAux 2 (x i)
  have hvals_card : vals.card = F.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj heq
    dsimp only at heq
    have hi_a : primeToPartAux 2 (x i) = v := (Finset.mem_filter.mp hi).right
    have hj_a : primeToPartAux 2 (x j) = v := (Finset.mem_filter.mp hj).right
    have hxi := primeToPart_mul_pow_padicVal 2 (x i)
    have hxj := primeToPart_mul_pow_padicVal 2 (x j)
    apply hx_mono.injective
    rw [← hxi, ← hxj, hi_a, hj_a, heq]
  have hvals_ne : vals.Nonempty := Finset.card_pos.mp (by omega)
  let vmin := vals.min' hvals_ne
  let vmax := vals.max' hvals_ne
  have hdiff_v : k ≤ vmax - vmin := by
    have hsub : vals ⊆ Icc vmin vmax := fun t ht =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le vals t ht, Finset.le_max' vals t ht⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc, hvals_card] at hle
    omega
  obtain ⟨imin, himinF, himin_v⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
  obtain ⟨imax, himaxF, himax_v⟩ := Finset.mem_image.mp (Finset.max'_mem vals hvals_ne)
  have hmin_eq : x imin = v * 2 ^ vmin := by
    have ha : primeToPartAux 2 (x imin) = v := (Finset.mem_filter.mp himinF).right
    rw [← primeToPart_mul_pow_padicVal 2 (x imin), ha, himin_v]
  have hmax_eq : x imax = v * 2 ^ vmax := by
    have ha : primeToPartAux 2 (x imax) = v := (Finset.mem_filter.mp himaxF).right
    rw [← primeToPart_mul_pow_padicVal 2 (x imax), ha, himax_v]
  have hpow : 2 ^ k * 2 ^ vmin ≤ 2 ^ vmax := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by
      have hle : vmin ≤ vmax := Finset.min'_le vals vmax (Finset.max'_mem vals hvals_ne)
      omega)
  have hmul : 2 ^ k * x imin ≤ x imax := by
    rw [hmin_eq, hmax_eq]
    calc 2 ^ k * (v * 2 ^ vmin) = v * (2 ^ k * 2 ^ vmin) := by ring
      _ ≤ v * 2 ^ vmax := Nat.mul_le_mul_left v hpow
  have h0_le := (fin_strictMono_ends hx_mono imin).left
  have hmax_le := (fin_strictMono_ends hx_mono imax).right
  exact (Nat.mul_le_mul_left (2 ^ k) h0_le).trans (hmul.trans hmax_le)

/-! ### Odd-Part Factorial Bounds for `k = 3` -/

private lemma primeToPart2_double_fac (m : ℕ) :
    primeToPartAux 2 (2 * m).factorial =
      (∏ j ∈ range m, (2 * j + 1)) * primeToPartAux 2 m.factorial := by
  induction m with
  | zero =>
    rw [mul_zero, Nat.factorial_zero, Finset.prod_range_zero, one_mul]
  | succ m ih =>
    have h2m_eq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have h2m : (2 * (m + 1)).factorial = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
      rw [h2m_eq, Nat.factorial_succ, Nat.factorial_succ]
    rw [h2m, (padicVal_mul Nat.prime_two (by omega)
      (mul_ne_zero (by omega) (Nat.factorial_ne_zero _))).left,
      (padicVal_mul Nat.prime_two (by omega) (Nat.factorial_ne_zero _)).left, ih]
    have hodd : primeToPartAux 2 (2 * m + 1) = 2 * m + 1 :=
      (primeToPart_and_padicVal_unique (v := 0) le_rfl
        (fun ⟨t, ht⟩ => by omega) (by ring)).left
    have h2m2 : 2 * m + 2 = 2 * (m + 1) := by omega
    have hpt2 : primeToPartAux 2 2 = 1 := by
      simpa using (padicVal_pow_self (k := 1) le_rfl).left
    have heven : primeToPartAux 2 (2 * m + 2) = primeToPartAux 2 (m + 1) := by
      rw [h2m2, (padicVal_mul Nat.prime_two (by decide) (by omega)).left, hpt2, one_mul]
    rw [hodd, heven, Finset.prod_range_succ, Nat.factorial_succ,
      (padicVal_mul Nat.prime_two (by omega) (Nat.factorial_ne_zero m)).left]
    ring

private lemma prod_odd_div3_shift (m r : ℕ) :
    (∏ j ∈ range (r + 1), (2 * ((m + 1 + j) / 3) + 1)) * (2 * (m / 3) + 1) =
    (∏ j ∈ range r, (2 * ((m + j) / 3) + 1)) *
      ((2 * ((m + r) / 3) + 1) * (2 * ((m + r + 1) / 3) + 1)) := by
  have h1 : ∏ j ∈ range (r + 1), (2 * ((m + j) / 3) + 1) =
      (∏ j ∈ range r, (2 * ((m + j) / 3) + 1)) * (2 * ((m + r) / 3) + 1) :=
    Finset.prod_range_succ _ r
  have hmr : m + (r + 1) = m + r + 1 := by omega
  have h2 : ∏ j ∈ range (r + 2), (2 * ((m + j) / 3) + 1) =
      (∏ j ∈ range (r + 1), (2 * ((m + j) / 3) + 1)) * (2 * ((m + r + 1) / 3) + 1) := by
    rw [Finset.prod_range_succ, hmr]
  have h3 : ∏ j ∈ range (r + 2), (2 * ((m + j) / 3) + 1) =
      (2 * (m / 3) + 1) * ∏ j ∈ range (r + 1), (2 * ((m + 1 + j) / 3) + 1) := by
    rw [Finset.prod_range_succ']
    simp only [add_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => by
      congr 2
      omega
  calc
    (∏ j ∈ range (r + 1), (2 * ((m + 1 + j) / 3) + 1)) * (2 * (m / 3) + 1)
        = ∏ j ∈ range (r + 2), (2 * ((m + j) / 3) + 1) := by rw [mul_comm, ← h3]
    _ = (∏ j ∈ range r, (2 * ((m + j) / 3) + 1)) *
          ((2 * ((m + r) / 3) + 1) * (2 * ((m + r + 1) / 3) + 1)) := by
        rw [h2, h1]
        ring

private lemma oddProd_le_div3_even (m : ℕ) :
    ∏ j ∈ range m, (2 * j + 1) ≤ ∏ j ∈ range m, (2 * ((m + j) / 3) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hR : (∏ j ∈ range (m + 1), (2 * ((m + 1 + j) / 3) + 1)) * (2 * (m / 3) + 1) =
        (∏ j ∈ range m, (2 * ((m + j) / 3) + 1)) *
          ((2 * ((2 * m) / 3) + 1) * (2 * ((2 * m + 1) / 3) + 1)) := by
      simpa [show m + m = 2 * m by omega] using prod_odd_div3_shift m m
    have hq : (2 * m + 1) * (2 * (m / 3) + 1) ≤
        (2 * ((2 * m) / 3) + 1) * (2 * ((2 * m + 1) / 3) + 1) := by
      set k := m / 3
      set r := m % 3
      have hmr : m = 3 * k + r := (Nat.div_add_mod m 3).symm
      have hr3 : r < 3 := Nat.mod_lt m (by decide)
      interval_cases r
      · have h1 : (2 * m) / 3 = 2 * k := by omega
        have h2 : (2 * m + 1) / 3 = 2 * k := by omega
        rw [h1, h2]
        nlinarith
      · have h1 : (2 * m) / 3 = 2 * k := by omega
        have h2 : (2 * m + 1) / 3 = 2 * k + 1 := by omega
        rw [h1, h2]
        nlinarith
      · have h1 : (2 * m) / 3 = 2 * k + 1 := by omega
        have h2 : (2 * m + 1) / 3 = 2 * k + 1 := by omega
        rw [h1, h2]
        nlinarith
    have hpos : 0 < 2 * (m / 3) + 1 := by omega
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [Finset.prod_range_succ, mul_assoc, hR]
    exact Nat.mul_le_mul ih hq

private lemma oddProd_le_div3_odd {m : ℕ} (hm : 6 ≤ m) :
    (2 * m + 1) * ∏ j ∈ range m, (2 * j + 1) ≤
      ∏ j ∈ range (m + 1), (2 * ((m + j) / 3) + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm6 : m = 5
    · subst hm6
      decide
    · have hm' : 6 ≤ m := by omega
      have hih := ih hm'
      have hR : (∏ j ∈ range (m + 2), (2 * ((m + 1 + j) / 3) + 1)) * (2 * (m / 3) + 1) =
          (∏ j ∈ range (m + 1), (2 * ((m + j) / 3) + 1)) *
            ((2 * ((2 * m + 1) / 3) + 1) * (2 * ((2 * m + 2) / 3) + 1)) := by
        simpa [show m + (m + 1) = 2 * m + 1 by omega] using prod_odd_div3_shift m (m + 1)
      have hq : (2 * m + 3) * (2 * (m / 3) + 1) ≤
          (2 * ((2 * m + 1) / 3) + 1) * (2 * ((2 * m + 2) / 3) + 1) := by
        set k := m / 3
        set r := m % 3
        have hmr : m = 3 * k + r := (Nat.div_add_mod m 3).symm
        have hk2 : 2 ≤ k := by omega
        have hr3 : r < 3 := Nat.mod_lt m (by decide)
        interval_cases r
        · have h1 : (2 * m + 1) / 3 = 2 * k := by omega
          have h2 : (2 * m + 2) / 3 = 2 * k := by omega
          rw [h1, h2]
          nlinarith
        · have h1 : (2 * m + 1) / 3 = 2 * k + 1 := by omega
          have h2 : (2 * m + 2) / 3 = 2 * k + 1 := by omega
          rw [h1, h2]
          nlinarith
        · have h1 : (2 * m + 1) / 3 = 2 * k + 1 := by omega
          have h2 : (2 * m + 2) / 3 = 2 * k + 2 := by omega
          rw [h1, h2]
          nlinarith
      have hpos : 0 < 2 * (m / 3) + 1 := by omega
      apply Nat.le_of_mul_le_mul_right _ hpos
      rw [Finset.prod_range_succ, hR]
      have hL : (2 * (m + 1) + 1) * ((∏ j ∈ range m, (2 * j + 1)) * (2 * m + 1)) *
          (2 * (m / 3) + 1) =
          ((2 * m + 1) * ∏ j ∈ range m, (2 * j + 1)) *
            ((2 * m + 3) * (2 * (m / 3) + 1)) := by ring
      rw [hL]
      exact Nat.mul_le_mul hih hq

private lemma primeToPart2_fac_lt_of_factor {k a v B : ℕ}
    (hfac : k.factorial = a * 2 ^ v) (hodd : ¬ 2 ∣ a) (hlt : a < B) :
    primeToPartAux 2 k.factorial < B := by
  have huniq := (primeToPart_and_padicVal_unique le_rfl hodd hfac.symm).left
  omega

private lemma primeToPart2_fac_lt_div3 {e : ℕ} (he : 8 ≤ e) :
    primeToPartAux 2 e.factorial < ∏ i ∈ range e, (2 * (i / 3) + 1) := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases hlt16 : e < 16
    · interval_cases e
      · exact primeToPart2_fac_lt_of_factor (a := 315) (v := 7) (by decide) (by decide) (by decide)
      · exact primeToPart2_fac_lt_of_factor (a := 2835) (v := 7) (by decide) (by decide)
          (by decide)
      · exact primeToPart2_fac_lt_of_factor (a := 14175) (v := 8) (by decide) (by decide)
          (by decide)
      · exact primeToPart2_fac_lt_of_factor (a := 155925) (v := 8) (by decide) (by decide)
          (by decide)
      · exact primeToPart2_fac_lt_of_factor (a := 467775) (v := 10) (by decide) (by decide)
          (by decide)
      · exact primeToPart2_fac_lt_of_factor (a := 6081075) (v := 10) (by decide) (by decide)
          (by decide)
      · exact primeToPart2_fac_lt_of_factor (a := 42567525) (v := 11) (by decide) (by decide)
          (by decide)
      · exact primeToPart2_fac_lt_of_factor (a := 638512875) (v := 11) (by decide) (by decide)
          (by decide)
    · set m := e / 2
      have hm8 : 8 ≤ m := by omega
      have hih := ih m (by omega) hm8
      rcases Nat.even_or_odd' e with ⟨k, hek | hek⟩
      · have he_eq : e = 2 * m := by omega
        have h2m : 2 * m = m + m := by omega
        rw [he_eq, primeToPart2_double_fac m, h2m, Finset.prod_range_add,
          mul_comm (∏ j ∈ range m, (2 * j + 1))]
        have hpos : 0 < ∏ j ∈ range m, (2 * j + 1) :=
          Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => by omega)
        exact Nat.mul_lt_mul_of_lt_of_le' hih (oddProd_le_div3_even m) hpos
      · have he_eq : e = 2 * m + 1 := by omega
        rw [he_eq, Nat.factorial_succ,
          (padicVal_mul Nat.prime_two (by omega) (Nat.factorial_ne_zero _)).left,
          primeToPart2_double_fac m]
        have hodd : primeToPartAux 2 (2 * m + 1) = 2 * m + 1 :=
          (primeToPart_and_padicVal_unique (v := 0) le_rfl
            (fun ⟨t, ht⟩ => by omega) (by ring)).left
        rw [hodd]
        have h2m1 : 2 * m + 1 = m + (m + 1) := by omega
        conv_rhs => rw [h2m1, Finset.prod_range_add]
        have hL : (2 * m + 1) * ((∏ j ∈ range m, (2 * j + 1)) * primeToPartAux 2 m.factorial) =
            primeToPartAux 2 m.factorial * ((2 * m + 1) * ∏ j ∈ range m, (2 * j + 1)) := by ring
        rw [hL]
        have hpos : 0 < (2 * m + 1) * ∏ j ∈ range m, (2 * j + 1) :=
          Nat.mul_pos (by omega)
            (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => by omega))
        exact Nat.mul_lt_mul_of_lt_of_le' hih (oddProd_le_div3_odd (by omega)) hpos

end OddPartPigeonhole

/-! ### Finite-Case Checks and Complete Binary Elimination -/

section BinaryClassification

private lemma binary_e3_eq_23 {n : ℕ} (hn8 : 8 ≤ n) (hn23 : n ≤ 23) (hdvd : 4 ∣ n + 1)
    (hpt1 : primeToPartAux 2 (sphereVol 2 n 3) = 1) : n = 23 := by
  interval_cases n
  all_goals try omega
  · exact absurd hpt1 (primeToPart_ne_one_of_factor le_rfl (a := 29) (v := 3)
      (by decide) (by decide) (by decide))
  · exact absurd hpt1 (primeToPart_ne_one_of_factor le_rfl (a := 9) (v := 6)
      (by decide) (by decide) (by decide))
  · exact absurd hpt1 (primeToPart_ne_one_of_factor le_rfl (a := 145) (v := 3)
      (by decide) (by decide) (by decide))

private lemma binary_e4_to_7_impossible {n e : ℕ} (he4 : 4 ≤ e) (he7 : e ≤ 7)
    (hn_ge : 6 * e + 5 ≤ n) (hdvd : e + 1 ∣ n + 1)
    (hquad : 9 * (n + 1) ^ 2 < 100 * (e - 1) * (n + 1 - e))
    (hpt1 : primeToPartAux 2 (sphereVol 2 n e) = 1) : False := by
  have hkill : ∀ {n₀ e₀ a v : ℕ}, n = n₀ → e = e₀ → sphereVol 2 n₀ e₀ = a * 2 ^ v →
      ¬ 2 ∣ a → 2 ≤ a → False := by
    rintro n₀ e₀ a v rfl rfl hfac hodd ha2
    exact primeToPart_ne_one_of_factor le_rfl hfac hodd ha2 hpt1
  zify [show 1 ≤ e by omega, show e ≤ n + 1 by omega] at hquad hn_ge
  interval_cases e
  · norm_num at hquad hn_ge
    nlinarith
  · norm_num at hquad hn_ge
    have hn39 : (n : ℤ) ≤ 39 := by nlinarith
    exact hkill (by omega : n = 35) rfl (a := 48021) (v := 3) (by decide) (by decide) (by decide)
  · norm_num at hquad hn_ge
    have hn47 : (n : ℤ) ≤ 47 := by nlinarith
    exact hkill (by omega : n = 41) rfl (a := 2679289) (v := 1) (by decide) (by decide) (by decide)
  · norm_num at hquad hn_ge
    have hn58 : (n : ℤ) ≤ 58 := by nlinarith
    rcases (by omega : n = 47 ∨ n = 55) with h | h
    · exact hkill h rfl (a := 147185) (v := 9) (by decide) (by decide) (by decide)
    · exact hkill h rfl (a := 920957) (v := 8) (by decide) (by decide) (by decide)

private lemma binary_n_quad_of_var {n e : ℕ} (he : 2 ≤ e) (hen : e ≤ n)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hprod : (∏ i : Fin e, primeToPartAux 2 (x i)) = primeToPartAux 2 e.factorial)
    (hsym : x ⟨0, by omega⟩ + x ⟨e - 1, by omega⟩ = n + 1)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly 2 n e =
      Polynomial.C ((2 : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    2 * ((n : ℚ) + 1) ^ 2 ≤
      3 * (e : ℚ) * ((e : ℚ) - 1) * (3 * ((n : ℚ) - (e : ℚ)) + ((e : ℚ) + 1)) := by
  have hrat := (root_ratio_primePow Nat.prime_two he hx_mono hprod).ratio_p2 rfl
  have hv := (lloyd_roots_vieta_and_var (by omega : 1 ≤ 2) (by omega) (by omega) hsplit).right
  set x0 : ℚ := (x ⟨0, by omega⟩ : ℚ)
  set xe : ℚ := (x ⟨e - 1, by omega⟩ : ℚ)
  set μ : ℚ := (∑ i : Fin e, (x i : ℚ)) / (e : ℚ)
  have hsym_q : x0 + xe = (n : ℚ) + 1 := by
    dsimp only [x0, xe]
    exact_mod_cast hsym
  have hrat_q : 2 * x0 ≤ xe := by
    dsimp only [x0, xe]
    exact_mod_cast hrat
  have hdiff : (n : ℚ) + 1 ≤ 3 * (xe - x0) := by linarith
  have hsq : ((n : ℚ) + 1) ^ 2 ≤ 9 * (xe - x0) ^ 2 := by
    have hnn : (0 : ℚ) ≤ (n : ℚ) + 1 := by positivity
    nlinarith
  have hcs : (xe - x0) ^ 2 / 2 ≤ ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 := by
    have hsub : ({⟨0, by omega⟩, ⟨e - 1, by omega⟩} : Finset (Fin e)) ⊆ univ := subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => sq_nonneg ((x i : ℚ) - μ))
    have hne0e : (⟨0, by omega⟩ : Fin e) ≠ ⟨e - 1, by omega⟩ := by
      intro h
      have hval := congr_arg Fin.val h
      dsimp only at hval
      omega
    rw [Finset.sum_pair hne0e] at hle
    nlinarith [sq_nonneg ((xe - μ) + (x0 - μ))]
  have hvar48 : 48 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
      4 * (e : ℚ) * ((e : ℚ) - 1) * (3 * ((n : ℚ) - (e : ℚ)) + ((e : ℚ) + 1)) := by
    cast_linarith [hv]
  linarith

private lemma binary_quad_of_oddPart_lt {n e k : ℕ} (he : 2 ≤ e) (hk : 1 ≤ k)
    {x : Fin e → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ i : Fin e, 1 ≤ x i)
    (hprod : (∏ i : Fin e, primeToPartAux 2 (x i)) = primeToPartAux 2 e.factorial)
    (hsym : x ⟨0, by omega⟩ + x ⟨e - 1, by omega⟩ = n + 1)
    (hcent : ((x ⟨e - 1, by omega⟩ : ℚ) - ((n + 1 : ℕ) : ℚ) / 2) ^ 2 <
      ((e - 1 : ℕ) : ℚ) * ((n + 1 - e : ℕ) : ℚ))
    (hodd_lt : primeToPartAux 2 e.factorial < ∏ i ∈ range e, (2 * (i / k) + 1)) :
    (2 ^ k - 1) ^ 2 * (n + 1) ^ 2 < 4 * (2 ^ k + 1) ^ 2 * (e - 1) * (n + 1 - e) := by
  have hrat := binary_oddPart_pigeonhole he hk hx_mono hx_pos hprod hodd_lt
  have hrat_q : ((2 ^ k : ℕ) : ℚ) * (x ⟨0, by omega⟩ : ℚ) ≤ (x ⟨e - 1, by omega⟩ : ℚ) := by
    exact_mod_cast hrat
  have hsym_q : (x ⟨0, by omega⟩ : ℚ) + (x ⟨e - 1, by omega⟩ : ℚ) = ((n + 1 : ℕ) : ℚ) := by
    exact_mod_cast hsym
  have h1r : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  set r : ℚ := ((2 ^ k : ℕ) : ℚ)
  set s : ℚ := (x ⟨e - 1, by omega⟩ : ℚ) - ((n + 1 : ℕ) : ℚ) / 2
  have hs_ge : (r - 1) * ((n + 1 : ℕ) : ℚ) ≤ 2 * (r + 1) * s := by
    have hrm : r * (x ⟨0, by omega⟩ : ℚ) + r * (x ⟨e - 1, by omega⟩ : ℚ) =
        r * ((n + 1 : ℕ) : ℚ) := by
      rw [← mul_add, hsym_q]
    simp only [s]
    linarith
  have hr1_nn : (0 : ℚ) ≤ r - 1 := by
    have h1 : (1 : ℚ) ≤ r := by
      dsimp only [r]
      exact_mod_cast h1r
    linarith
  have hsq : ((r - 1) * ((n + 1 : ℕ) : ℚ)) ^ 2 ≤ (2 * (r + 1) * s) ^ 2 := by
    have hnn : (0 : ℚ) ≤ (r - 1) * ((n + 1 : ℕ) : ℚ) := by positivity
    nlinarith
  have hq_lt : (r - 1) ^ 2 * ((n + 1 : ℕ) : ℚ) ^ 2 <
      4 * (r + 1) ^ 2 * ((e - 1 : ℕ) : ℚ) * ((n + 1 - e : ℕ) : ℚ) := by
    have hrp : (0 : ℚ) < 4 * (r + 1) ^ 2 := by positivity
    have hmul : 4 * (r + 1) ^ 2 * s ^ 2 <
        4 * (r + 1) ^ 2 * (((e - 1 : ℕ) : ℚ) * ((n + 1 - e : ℕ) : ℚ)) :=
      mul_lt_mul_of_pos_left hcent hrp
    linarith
  have hcast : (((2 ^ k - 1) ^ 2 * (n + 1) ^ 2 : ℕ) : ℚ) <
      (((4 * (2 ^ k + 1) ^ 2 * (e - 1) * (n + 1 - e) : ℕ) : ℚ)) := by
    push_cast [Nat.cast_sub h1r]
    simpa only [r, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using hq_lt
  exact_mod_cast hcast

/-- Complete binary elimination for `e ≥ 2` and `n ≥ 2e + 2`: the only survivor is the binary
Golay code with `(n, e) = (23, 3)` and `|C| = 2^12`. -/
lemma binary_perfectCode_classification {α : Type u} [Fintype α] [DecidableEq α]
    {n e : ℕ} (hq : Fintype.card α = 2) (he : 2 ≤ e) (hn : 2 * e + 2 ≤ n)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    n = 23 ∧ e = 3 ∧ C.card = 2 ^ 12 := by
  have hq2 : 2 ≤ Fintype.card α := by omega
  obtain ⟨x, hx_mono, hx_rng, _, hsplit⟩ := lloyd_theorem hq2 (by omega) (by omega) hC
  rw [hq] at hsplit
  have hx_pos : ∀ i : Fin e, 1 ≤ x i := fun i => (hx_rng i).left
  have hprod := primePow_lloyd_prod_primeToPart Nat.prime_two (f := 1) (by simpa using hq)
    hC (by simpa using hsplit)
  have hsym := binary_lloyd_roots_symm (by omega) (by omega) hx_mono hsplit
  have hdvd := binary_perfectCode_succ_dvd_succ hq (by omega) hC
  obtain ⟨s, _, hvol, _⟩ := sphereVol_eq_prime_pow_of_isPerfectCode Nat.prime_two (f := 1)
    (by simpa using hq) hC
  have hpt1 : primeToPartAux 2 (sphereVol 2 n e) = 1 := by
    rw [pow_one] at hvol
    rw [hvol]
    exact (padicVal_pow_self le_rfl).left
  -- Dispatch by radius `e = 2`, `e = 3`, `4 ≤ e ≤ 7`, and `e ≥ 8`.
  by_cases he2 : e = 2
  · exfalso
    subst he2
    have hq := binary_n_quad_of_var (by omega) (by omega) hx_mono hprod hsym hsplit
    norm_num at hq
    cast_nlinarith [hn, hq]
  · by_cases he3 : e = 3
    · subst he3
      have hq_var := binary_n_quad_of_var (by omega) (by omega) hx_mono hprod hsym hsplit
      have hn_le23 : n ≤ 23 := by
        norm_num at hq_var
        have hq_le : (n : ℚ) ≤ 23 := by nlinarith
        exact_mod_cast hq_le
      have hn23 : n = 23 := binary_e3_eq_23 (by omega) hn_le23 hdvd hpt1
      subst hn23
      exact ⟨rfl, rfl, card_of_perfectCode_sphereVol_pow (q := 2) (s := 11) (k := 12)
        hq hC (by decide) rfl⟩
    · exfalso
      have he4 : 4 ≤ e := by omega
      have hn_ge : 6 * e + 5 ≤ n :=
        binary_roots_gaps_and_n_ge he4 hn hx_mono hsplit
      have hcent := binary_root_centered_bound (by omega) (by omega) hx_mono hsplit
      by_cases he_le7 : e ≤ 7
      · have hodd_lt : primeToPartAux 2 e.factorial < ∏ i ∈ range e, (2 * (i / 2) + 1) := by
          interval_cases e
          · exact primeToPart2_fac_lt_of_factor (a := 3) (v := 3)
              (by decide) (by decide) (by decide)
          · exact primeToPart2_fac_lt_of_factor (a := 15) (v := 3)
              (by decide) (by decide) (by decide)
          · exact primeToPart2_fac_lt_of_factor (a := 45) (v := 4)
              (by decide) (by decide) (by decide)
          · exact primeToPart2_fac_lt_of_factor (a := 315) (v := 4)
              (by decide) (by decide) (by decide)
        have hquad := binary_quad_of_oddPart_lt (k := 2) (by omega) (by omega) hx_mono
          hx_pos hprod hsym hcent hodd_lt
        norm_num at hquad
        exact binary_e4_to_7_impossible he4 he_le7 hn_ge hdvd hquad hpt1
      · have he8 : 8 ≤ e := by omega
        have hquad := binary_quad_of_oddPart_lt (k := 3) (by omega) (by omega) hx_mono
          hx_pos hprod hsym hcent (primeToPart2_fac_lt_div3 he8)
        norm_num at hquad
        obtain ⟨d, rfl⟩ : ∃ d, n = 6 * e + 5 + d := ⟨n - (6 * e + 5), by omega⟩
        zify [show 1 ≤ e by omega, show e ≤ 6 * e + 5 + d + 1 by omega] at hquad
        nlinarith

end BinaryClassification

end Cslib.Code.TietavainenGolay
