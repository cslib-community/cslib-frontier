/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Ring

/-!
# Shared Complex FFT Helpers

Shared complex root of unity, zero-extension padding, and `O(n log n)` query-bound helper used by
FFT-based arithmetic query clients (`BoolConvolution`, `Toeplitz`).
-/

public section

namespace Cslib.Query

open Cslib Cslib.FreeM

/-- Principal complex root of unity `ω = exp(π i / 2 ^ k)` satisfying `ω ^ (2 ^ k) = -1`. -/
noncomputable def complexRootPowTwo (k : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / (2 ^ k : ℂ))

theorem complexRootPowTwo_pow_eq_neg_one (k : ℕ) :
    (complexRootPowTwo k) ^ (2 ^ k) = -1 := by
  rw [complexRootPowTwo, ← Complex.exp_natCast_mul]
  have hne : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
  have hmul : ((2 ^ k : ℕ) : ℂ) * (Real.pi * Complex.I / (2 ^ k : ℂ)) = Real.pi * Complex.I := by
    push_cast
    exact mul_div_cancel₀ _ hne
  rw [hmul, Complex.exp_pi_mul_I]

/-- Zero-extend a finite vector `v : Fin n → α` to length `N`. -/
@[expose] def zeroPad {α : Type*} [Zero α] {n : ℕ} (N : ℕ) (v : Fin n → α) (i : Fin N) : α :=
  if h : i.val < n then v ⟨i.val, h⟩ else 0

/-- Shared `O(n log n)` query estimate for any `fftMul` call whose length satisfies
`2 ^ (k + 1) ≤ 4 * n`. -/
theorem countQueries_fftMul_le_of_le_four_mul {α : Type} [One α]
    (oracle : {ι : Type} → ArithQuery α ι → ι) {n k : ℕ} (hn : 0 < n)
    (hN : 2 ^ (k + 1) ≤ 4 * n) (ω nInv : α) (a b : Fin (2 ^ (k + 1)) → α) :
    (fftMul k ω nInv a b).countQueries oracle ≤ 28 * n * (Nat.log 2 n + 2) := by
  have hfft := countQueries_fftMul_le oracle k ω nInv a b
  have hlog : Nat.log 2 (2 ^ (k + 1)) ≤ Nat.log 2 n + 2 := by
    calc Nat.log 2 (2 ^ (k + 1)) ≤ Nat.log 2 (4 * n) := Nat.log_mono_right hN
      _ = Nat.log 2 (n * 2 * 2) := by ring_nf
      _ = Nat.log 2 n + 2 := by
        rw [Nat.log_mul_base one_lt_two (by omega), Nat.log_mul_base one_lt_two hn.ne']
  calc (fftMul k ω nInv a b).countQueries oracle
      ≤ 7 * 2 ^ (k + 1) * Nat.log 2 (2 ^ (k + 1)) := hfft
    _ ≤ 7 * (4 * n) * (Nat.log 2 n + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 7 hN) hlog
    _ = 28 * n * (Nat.log 2 n + 2) := by ring

end Cslib.Query
