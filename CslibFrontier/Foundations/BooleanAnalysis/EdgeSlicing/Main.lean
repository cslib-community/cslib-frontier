/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.EdgeSlicing.Comparison
public import Mathlib.Data.Nat.Log

/-!
# Hypercube edge slicing: `S(n) ≥ n / (20 ⌊log₃ n⌋ + 8)` (Wang–Zhang, Theorem 1.1)

Prototype. If `m` affine hyperplanes strictly slice every edge of `{±1}^n`, then
`n ≤ (20 ⌊log₃ n⌋ + 8) m`. First for forms that vanish on no vertex (Lemmas 2.1–2.3), then in
general by shifting each offset by less than its smallest nonzero value on the cube.

Source: Y. Wang, Z. Zhang, *Hypercube Edge Slicing: An n^{1−o(1)} Lower Bound*,
arXiv 2612.20555 (2026, not refereed).
-/

public section

namespace Cslib.EdgeSlicing

open Finset Cslib.BitString

variable {n m : ℕ} {b : Fin m → ℝ} {a : Fin m → Fin n → ℝ}

theorem sum_overlap_div_ge (hN : NonVanishing b a) (s : Fin m → ℕ) :
    (n : ℝ) - 2 * ((∑ j, s j : ℕ) : ℝ) ≤ ∑ i, overlap i (Fs b a s) / Z b a s := by
  have hZ := Z_pos hN s
  have h4 := sum_energy_Fs_le (b := b) (a := a) s
  have : ∑ i, overlap i (Fs b a s) / Z b a s
      = n - 2 * ((∑ i, energy i (Fs b a s)) / Z b a s) := by
    simp_rw [overlap_eq]
    rw [← Finset.sum_div, sum_sub_distrib, ← mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold Z at hZ ⊢
    rw [sub_div, mul_div_assoc, div_self (ne_of_gt hZ), mul_one, mul_div_assoc]
  rw [this]
  have h5 : (∑ i, energy i (Fs b a s)) / Z b a s ≤ ((∑ j, s j : ℕ) : ℝ) := by
    rw [div_le_iff₀ hZ]; exact h4
  linarith

theorem card_le_of_box {k : ℕ} {s : Fin m → ℕ} (hs : s ∈ box m k) :
    ((∑ j, s j : ℕ) : ℝ) ≤ (k : ℝ) * m := by
  have : ∑ j, s j ≤ ∑ _j : Fin m, k := sum_le_sum fun j _ => mem_box.mp hs j
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  rw [mul_comm] at this
  exact_mod_cast this

/-- **Theorem 1.1 of Wang–Zhang** for forms that vanish on no vertex. -/
theorem slicing_bound_of_nonVanishing (hS : Slices b a) (hN : NonVanishing b a) :
    (n : ℝ) ≤ (20 * (Nat.log 3 n : ℝ) + 8) * m := by
  set k := Nat.log 3 n
  set B := box m k
  set p0 := pw k 0
  have hshift : ∀ (i : Fin n) (j : Fin m), (∑ s ∈ B, W k s * fji hS j i s - p0) / 3
      ≤ ∑ s ∈ B, W k s * fji hS j i (up s j) := fun i j =>
    shift_ge k j (fun s => fji hS j i s) (fun s => fji_nonneg hS hN j i s)
      (fun s => fji_le_one hS hN j i s)
  -- right side
  have hR : ∑ i : Fin n, ∑ j : Fin m, ∑ s ∈ B, W k s * fji hS j i (up s j)
      ≤ 6 * (k * m) + 2 * m := by
    have e : ∑ i : Fin n, ∑ j : Fin m, ∑ s ∈ B, W k s * fji hS j i (up s j)
        = ∑ s ∈ B, W k s * ∑ i, U hS i s := by
      calc ∑ i : Fin n, ∑ j : Fin m, ∑ s ∈ B, W k s * fji hS j i (up s j)
          = ∑ i : Fin n, ∑ s ∈ B, ∑ j : Fin m, W k s * fji hS j i (up s j) :=
            sum_congr rfl fun i _ => sum_comm
        _ = ∑ s ∈ B, ∑ i : Fin n, ∑ j : Fin m, W k s * fji hS j i (up s j) := sum_comm
        _ = _ := sum_congr rfl fun s _ => by
            rw [mul_sum]
            exact sum_congr rfl fun i _ => by rw [← sum_fji_up, mul_sum]
    rw [e]
    calc ∑ s ∈ B, W k s * ∑ i, U hS i s ≤ ∑ s ∈ B, W k s * (6 * (k * m) + 2 * m) := by
          refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (W_nonneg k s)
          have := sum_U_le hS hN s
          have := card_le_of_box hs
          linarith
      _ = 6 * (k * m) + 2 * m := by rw [← sum_mul, sum_W, one_mul]
  -- left side
  have hL : ((n : ℝ) - 2 * (k * m) - n * m * p0) / 3
      ≤ ∑ i : Fin n, ∑ j : Fin m, (∑ s ∈ B, W k s * fji hS j i s - p0) / 3 := by
    have eX : ∑ i : Fin n, ∑ j : Fin m, ∑ s ∈ B, W k s * fji hS j i s
        = ∑ s ∈ B, W k s * ∑ i, overlap i (Fs b a s) / Z b a s := by
      calc ∑ i : Fin n, ∑ j : Fin m, ∑ s ∈ B, W k s * fji hS j i s
          = ∑ i : Fin n, ∑ s ∈ B, ∑ j : Fin m, W k s * fji hS j i s :=
            sum_congr rfl fun i _ => sum_comm
        _ = ∑ s ∈ B, ∑ i : Fin n, ∑ j : Fin m, W k s * fji hS j i s := sum_comm
        _ = _ := sum_congr rfl fun s _ => by
            rw [mul_sum]
            exact sum_congr rfl fun i _ => by rw [← sum_fji, mul_sum]
    have e : ∑ i : Fin n, ∑ j : Fin m, (∑ s ∈ B, W k s * fji hS j i s - p0) / 3
        = (∑ s ∈ B, W k s * ∑ i, overlap i (Fs b a s) / Z b a s - n * m * p0) / 3 := by
      rw [← eX]
      simp only [sub_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_div]
      ring
    rw [e]
    have : (n : ℝ) - 2 * (k * m) ≤ ∑ s ∈ B, W k s * ∑ i, overlap i (Fs b a s) / Z b a s := by
      calc (n : ℝ) - 2 * (k * m) = ∑ s ∈ B, W k s * ((n : ℝ) - 2 * (k * m)) := by
            rw [← sum_mul, sum_W, one_mul]
        _ ≤ _ := by
          refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (W_nonneg k s)
          have := sum_overlap_div_ge hN s
          have := card_le_of_box hs
          linarith
    linarith
  -- the face mass
  have hp0 : (n : ℝ) * m * p0 ≤ 2 * m := by
    have hn : n < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hn' : (n : ℝ) ≤ 3 ^ (k + 1) - 1 := by
      have : n + 1 ≤ 3 ^ (k + 1) := hn
      have : ((n + 1 : ℕ) : ℝ) ≤ ((3 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have hd := den_pos k
    simp only [p0, pw, pow_zero, mul_one]
    rw [show (n : ℝ) * m * (2 / (3 ^ (k + 1) - 1)) = 2 * m * (n / (3 ^ (k + 1) - 1)) by ring]
    have : (n : ℝ) / (3 ^ (k + 1) - 1) ≤ 1 := (div_le_one hd).mpr hn'
    have hm : (0 : ℝ) ≤ 2 * m := by positivity
    nlinarith
  have htot := hL.trans ((sum_le_sum fun i _ => sum_le_sum fun j _ => hshift i j).trans hR)
  nlinarith

/-! ### Removing the non-vanishing assumption -/

theorem L_shift (b : Fin m → ℝ) (a : Fin m → Fin n → ℝ) (ε : Fin m → ℝ) (j : Fin m)
    (x : Fin n → Bool) : L (fun j => b j + ε j) a j x = L b a j x + ε j := by
  unfold L aff; ring

/-- Shifting each offset by half the smallest nonzero absolute value keeps every slice and makes
every form nonzero on the cube. -/
theorem exists_nonVanishing (hS : Slices b a) :
    ∃ b' : Fin m → ℝ, Slices b' a ∧ NonVanishing b' a := by
  classical
  set g : Fin m → (Fin n → Bool) → ℝ := fun j x => if L b a j x = 0 then 1 else |L b a j x|
  set ε : Fin m → ℝ := fun j => (univ.inf' univ_nonempty (g j)) / 2
  have hgpos : ∀ j x, 0 < g j x := by
    intro j x; simp only [g]; split_ifs with h
    · exact one_pos
    · exact abs_pos.mpr h
  have hεpos : ∀ j, 0 < ε j := by
    intro j
    have : 0 < univ.inf' univ_nonempty (g j) :=
      (lt_inf'_iff univ_nonempty).mpr fun x _ => hgpos j x
    simp only [ε]; positivity
  have hεlt : ∀ j x, L b a j x ≠ 0 → ε j < |L b a j x| := by
    intro j x hx
    have h1 : univ.inf' univ_nonempty (g j) ≤ g j x := inf'_le _ (mem_univ x)
    have h2 : g j x = |L b a j x| := by simp [g, hx]
    have h3 : 0 < univ.inf' univ_nonempty (g j) :=
      (lt_inf'_iff univ_nonempty).mpr fun x _ => hgpos j x
    simp only [ε]; linarith
  refine ⟨fun j => b j + ε j, ?_, ?_⟩
  · intro x i
    obtain ⟨j, hj⟩ := hS x i
    refine ⟨j, ?_⟩
    rw [L_shift, L_shift]
    have hx : L b a j x ≠ 0 := fun h => by rw [h, zero_mul] at hj; exact lt_irrefl _ hj
    have hy : L b a j (flip i x) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact lt_irrefl _ hj
    have e1 := hεlt j x hx
    have e2 := hεlt j (flip i x) hy
    have e0 := hεpos j
    rcases lt_or_gt_of_ne hx with h | h
    · have hy' : 0 < L b a j (flip i x) := by
        by_contra hc; push Not at hc; nlinarith
      rw [abs_of_neg h] at e1
      have : L b a j x + ε j < 0 := by linarith
      exact mul_neg_of_neg_of_pos this (by linarith)
    · have hy' : L b a j (flip i x) < 0 := by
        by_contra hc; push Not at hc; nlinarith
      rw [abs_of_neg hy'] at e2
      have : L b a j (flip i x) + ε j < 0 := by linarith
      exact mul_neg_of_pos_of_neg (by linarith) this
  · intro j x
    rw [L_shift]
    by_cases h : L b a j x = 0
    · rw [h, zero_add]; exact (hεpos j).ne'
    · intro h'
      have := hεlt j x h
      have : |L b a j x| = ε j := by rw [show L b a j x = -ε j by linarith, abs_neg,
        abs_of_pos (hεpos j)]
      linarith

/-- **Hypercube edge slicing (Wang–Zhang, Theorem 1.1)**: if `m` affine forms strictly slice every
edge of `{±1}^n`, then `n ≤ (20 ⌊log₃ n⌋ + 8) m`. -/
theorem slicing_bound (hS : Slices b a) : n ≤ (20 * Nat.log 3 n + 8) * m := by
  obtain ⟨b', hS', hN'⟩ := exists_nonVanishing hS
  have := slicing_bound_of_nonVanishing hS' hN'
  exact_mod_cast this

end Cslib.EdgeSlicing
