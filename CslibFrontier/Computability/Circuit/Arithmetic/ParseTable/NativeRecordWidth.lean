/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordClock

/-!
# Simultaneous clock and word bounds for the record verifier

The public slot verifier has room for both its computation and the largest
workspace address. A single choice of reservation exponent works for all
smaller circuit exponents and any fixed polynomial auxiliary work.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 16 and 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier
open Cslib.WordRAM Filter Real

/-- The actual border word width can address a fourth power of the input reservation volume. -/
private theorem fourth_power_le_border_words {X : ℕ} (hX : 2 ≤ X) :
    X ^ 4 ≤ 2 ^ ⌈20 * logb 2 (X : ℝ)⌉₊ := by
  have h₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx : 0 < (X : ℝ) := zero_lt_one.trans_le h₁
  have h := (logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (pow_pos hx 4)).mp (show logb 2 ((X : ℝ) ^ 4) ≤ (⌈20 * logb 2 (X : ℝ)⌉₊ : ℝ) from by
      rw [logb_pow]
      exact (mul_le_mul_of_nonneg_right (by norm_num : ((4 : ℕ) : ℝ) ≤ 20)
        (logb_nonneg (by norm_num) h₁)).trans (Nat.le_ceil _))
  rw [rpow_natCast] at h
  exact_mod_cast h

/-- At the prescribed word width the fourth power of the volume is a lower
bound on the address space. This suffices for the quadratic writer and directory layouts. -/
theorem border_word_estimates {n R : ℕ} (hX : 4096 ≤ n * R) :
    let W := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
    40 ≤ W ∧ W ≤ 20 * (n * R) ∧ (n * R) ^ 4 ≤ 2 ^ W ∧ Fits W (2048 * (n * R) ^ 2) := by
  rw [← Nat.cast_mul]
  intro W
  let X := n * R
  have hbits := fourth_power_le_border_words (show 2 ≤ X by omega)
  have hlog : logb 2 (X : ℝ) ≤ X := by
    apply (logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).2
    rw [rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := X)).le
  refine ⟨?_, Nat.ceil_le.mpr ?_, hbits, ?_⟩
  · exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
      ((show 2 ^ 40 ≤ (4096 : ℕ) ^ 4 by decide).trans ((Nat.pow_le_pow_left hX 4).trans hbits))
  · rw [Nat.cast_mul 20 (n * R), Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hlog (by norm_num)
  · have hx : 2048 < X ^ 2 :=
      (by decide : 2048 < 4096).trans_le (hX.trans (Nat.le_self_pow (by decide) X))
    exact (Nat.mul_lt_mul_of_pos_right hx (by positivity : 0 < X ^ 2)).trans_le
      (by rw [← pow_add]; exact hbits)

/-- Rounding down the shorter clock stays within the input reservation volume. -/
theorem short_clock_le {n R : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 ≤ b) :
    ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊ ≤ n * R := by
  apply Nat.floor_le_of_le
  rw [Nat.cast_mul, mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hn) (sub_le_self 1 hb)) (by positivity)

/-- The square of the input reservation volume is an integer upper bound even
after rounding the larger clock up. -/
theorem large_clock_le_sq {n R : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : b ≤ 1) :
    ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ ≤ (n * R) ^ 2 := by
  obtain rfl | hR := Nat.eq_zero_or_pos R
  · simp
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, Nat.cast_mul, mul_comm (n : ℝ), mul_pow]
  refine mul_le_mul (le_self_pow₀ (Nat.one_le_cast.mpr hR) (by decide)) ?_
    (by positivity) (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num; linarith)

/-- At the manuscript's actual word width, every address through the larger clock fits. -/
theorem fits_border_clock {n R : ℕ} (hn : 2 ≤ n) (hR : 0 < R) {b : ℝ} (hb : b ≤ 1) :
    Fits ⌈20 * logb 2 ((n : ℝ) * R)⌉₊ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ := by
  have hX := hn.trans (Nat.le_mul_of_pos_right n hR)
  rw [← Nat.cast_mul]
  exact (large_clock_le_sq (by omega : 1 ≤ n) hb).trans_lt
    ((Nat.pow_lt_pow_right hX (by decide : 2 < 4)).trans_le (fourth_power_le_border_words hX))

/-- The larger-clock work also dominates the physical layout and the maximum reading,
guessing, and tally sizes, up to a linear overhead in the input length and circuit size. -/
private theorem resource_le_pathTicks (w s n p : ℕ) :
    let k := 2 * n - 1
    space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2 ≤
      pathTicks w s n k p + (20 * n + s + 12) := by
  dsimp only
  rw [space_eq, pathTicks, ticks_eq]
  have hk : 2 * n - 1 ≤ 2 * n := by omega
  have hp : (7 * (2 * n - 1) + n) * p + p * (2 * n - 1) + p ≤
      (104 * (2 * n - 1) + 22 * n + 60) * p := by
    rw [Nat.mul_comm p (2 * n - 1)]
    nlinarith
  omega

/-- One reservation exponent simultaneously covers the native clock, the packed verifier's
whole memory, the processor and exponent counts, and the six-word stride at the prescribed
hardware width. Additional polynomial auxiliary work still fits. -/
theorem exists_large_clock_with_width {b : ℝ} (hb : 0 < b) (processors : ℕ → ℕ)
    (hp : PolynomiallyBounded processors) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < b ∧
      ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ aux : ℕ → ℕ, PolynomiallyBounded aux →
        ∀ᶠ n : ℕ in atTop,
          let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
          let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
          let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
          let k := 2 * n - 1
          ∀ p ≤ R * processors w,
            pathTicks w s n k p + aux (s + n + w) ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ ∧
            Fits w (space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2) := by
  let b' := min b 1
  obtain ⟨ρ, hpos, hr, H⟩ :=
    exists_large_clock (show 0 < b' from lt_min hb zero_lt_one) processors hp
  refine ⟨ρ, hpos, hr.trans_le (min_le_left _ _), fun σ hs hσ aux haux => ?_⟩
  let total (M : ℕ) := aux M + (21 * M + 12)
  have htotal : PolynomiallyBounded total := by dsimp [total]; fun_prop
  filter_upwards [H σ hs hσ total htotal, eventually_ge_atTop 2] with n H hn
  let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
  let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
  let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
  let k := 2 * n - 1
  change ∀ p ≤ R * processors w, _ ∧ _
  intro p hproc
  have htime := H p hproc
  change pathTicks w s n k p + total (s + n + w) ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b')⌉₊ at htime
  have hword := fits_border_clock (R := R) hn
    (show 0 < R by dsimp [R]; positivity) (min_le_right b 1)
  have hcmp : ⌈(R : ℝ) * (n : ℝ) ^ (1 + b')⌉₊ ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ := by
    gcongr
    · exact_mod_cast (show 1 ≤ n by omega)
    · exact min_le_left _ _
  have hres := resource_le_pathTicks w s n p
  change space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2 ≤ pathTicks w s n k p + _ at hres
  change Fits w ⌈(R : ℝ) * (n : ℝ) ^ (1 + b')⌉₊ at hword
  change pathTicks w s n k p + aux (s + n + w) ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ ∧
    Fits w (space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2)
  dsimp only [total] at htime
  exact ⟨le_trans (by omega) (htime.trans hcmp), hword.of_le (by omega)⟩

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier
