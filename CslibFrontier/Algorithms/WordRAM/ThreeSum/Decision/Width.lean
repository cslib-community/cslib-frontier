/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Decision.Program
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Host.Width
import CslibFrontier.Tactic.NatLog

/-!
# Logarithmic physical width for the complete ordinary host

The coefficient depends only on the fixed magnitude exponent and the concrete finite callee.
It covers the native computation of the preprocessing word envelope, the live-frontier matrix arena,
and the callee's actual logarithmic-width obligation. No width depends on input values.

## Main definitions

* `widthCoefficient`, `width`: positive uniform physical-width threshold.

## Main results

* `preprocessing_width_le`: reuse the complete preprocessing threshold.
* `margin_fits`: polynomial envelope with three extra signed representation bits.
* `callee_width`: the actual free pointer, filler and side satisfy the concrete callee contract.

These coarse polynomial bounds are original.
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Decision

open Cslib.WordRAM

/-- This native width is positive for every length and exponent. -/
theorem width_pos (κ d n : ℕ) : 0 < width κ d n := by
  have hL : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by decide) (by omega)
  dsimp only [width, widthCoefficient]
  positivity

/-- The complete preprocessing's physical threshold is covered. -/
theorem preprocessing_width_le (κ d n : ℕ) : ChanHe.Preprocessing.width κ n ≤ width κ d n := by
  rw [ChanHe.Preprocessing.width_eq]
  exact Nat.mul_le_mul_right _ (by dsimp only [widthCoefficient]; omega)

/-- Enough physical bits remain for the signed compiler's two bits and its signed range. -/
theorem four_le_width (κ d n : ℕ) : 4 ≤ width κ d n := by
  have hL : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by decide) (by omega)
  have hC : 4 ≤ widthCoefficient κ d := by dsimp only [widthCoefficient]; omega
  exact hC.trans (by
    simpa only [width, Nat.mul_one] using Nat.mul_le_mul_left (widthCoefficient κ d) hL)

/-- A polynomial envelope for every local caller arithmetic result fits with a signed margin. -/
theorem margin_fits {κ d n w : ℕ} (hw : width κ d n ≤ w) :
    Fits (w - 3) ((n + 2) ^ (envelopeExponent κ + 5)) := by
  have hL : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by decide) (by omega)
  have hwide : (envelopeExponent κ + 5) * Nat.clog 2 (n + 2) + 4 ≤ w := by
    have hC : envelopeExponent κ + 9 ≤ widthCoefficient κ d := by
      dsimp only [widthCoefficient]
      nlinarith
    have hh := Nat.mul_le_mul_right (Nat.clog 2 (n + 2)) hC
    change widthCoefficient κ d * Nat.clog 2 (n + 2) ≤ w at hw
    nlinarith
  have hle : (n + 2) ^ (envelopeExponent κ + 5) ≤
      2 ^ (Nat.clog 2 (n + 2) * (envelopeExponent κ + 5)) := by nat_log
  rw [Nat.mul_comm] at hwide
  exact hle.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))

/-- Thirty-two times the value bound remains within the small extra polynomial margin. -/
theorem envelope_margin (κ n : ℕ) :
    32 * (n + 2) ^ envelopeExponent κ ≤ (n + 2) ^ (envelopeExponent κ + 5) := by
  have h5 : 32 ≤ (n + 2) ^ 5 := (by decide : 32 ≤ 2 ^ 5).trans (by nat_log)
  nat_log

/-- The actual matrix arena, filler and side meet the finite callee's width guarantee. -/
theorem callee_width {κ d n N H w : ℕ} (hN : N < (n + 2) ^ envelopeExponent κ)
    (hH : H ≤ (n + 2) ^ envelopeExponent κ) (hw : width κ d n ≤ w) :
    d * Nat.clog 2 (H +
      3 * (Host.sideLength N * Host.sideLength N) +
      (2 * (n + 2) ^ envelopeExponent κ + 1) + Host.sideLength N + 2) ≤ w := by
  let V := (n + 2) ^ envelopeExponent κ
  have hV : 1 ≤ V := Nat.one_le_pow _ _ (by omega)
  have ha := Host.area_le N
  have ht : Host.sideLength N ≤ N + 1 := Nat.add_le_add_right (Nat.sqrt_le_self N) 1
  have hsize : H + 3 * (Host.sideLength N * Host.sideLength N) +
      (2 * V + 1) + Host.sideLength N + 2 ≤ 32 * V := by omega
  have hbound := hsize.trans (envelope_margin κ n)
  have hc : Nat.clog 2 (H + 3 * (Host.sideLength N * Host.sideLength N) +
      (2 * V + 1) + Host.sideLength N + 2) ≤
      (envelopeExponent κ + 5) * Nat.clog 2 (n + 2) := by nat_log
  have hd : d * (envelopeExponent κ + 5) * Nat.clog 2 (n + 2) ≤ w := by
    have hC : d * (envelopeExponent κ + 5) ≤ widthCoefficient κ d := by
      dsimp only [widthCoefficient]
      nlinarith
    exact (Nat.mul_le_mul_right (Nat.clog 2 (n + 2)) hC).trans hw
  exact (Nat.mul_le_mul_left d hc).trans (by simpa only [Nat.mul_assoc] using hd)

/-- Every integer in the polynomial margin fits the signed source width. -/
theorem signed_margin {κ d n w : ℕ} (hw : width κ d n ≤ w) (z : ℤ)
    (hz : |z| ≤ ((n + 2) ^ (envelopeExponent κ + 5) : ℕ)) :
    Cslib.GenericRAM.Signed.Fits (w - 2) z := by
  have hw4 := (four_le_width κ d n).trans hw
  have hp : (((n + 2) ^ (envelopeExponent κ + 5) : ℕ) : ℤ) <
      (2 : ℤ) ^ (w - 3) := by exact_mod_cast margin_fits hw
  obtain ⟨hlo, hhi⟩ := abs_le.mp hz
  dsimp only [Cslib.GenericRAM.Signed.Fits]
  rw [show w - 2 - 1 = w - 3 by omega]
  exact ⟨by omega, by omega, by omega⟩

/-- The runtime exponent and every power-loop result fit without an extra input premise. -/
theorem envelope_fits {κ d n w : ℕ} (hw : width κ d n ≤ w) :
    Fits w ((n + 2) ^ envelopeExponent κ) ∧ Fits w (envelopeExponent κ) ∧
      Fits w (n + 2) ∧ Fits w 3 := by
  let V := (n + 2) ^ envelopeExponent κ
  have hV : 1 ≤ V := Nat.one_le_pow _ _ (by omega)
  have hE : envelopeExponent κ ≤ V :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have hB : n + 2 ≤ V := Nat.le_self_pow (by dsimp only [envelopeExponent]; omega) _
  have hf := (margin_fits hw).mono (show w - 3 ≤ w by omega)
  have hm := envelope_margin κ n
  exact ⟨hf.of_le (by omega), hf.of_le (by omega),
    hf.of_le (by omega), hf.of_le (by omega)⟩

/-- All local caller premises follow from the single global logarithmic threshold. -/
theorem caller_fits {κ d n N H w : ℕ} (hN : N < (n + 2) ^ envelopeExponent κ)
    (hH : H ≤ (n + 2) ^ envelopeExponent κ) (hw : width κ d n ≤ w) :
    let V := (n + 2) ^ envelopeExponent κ
    (∀ s < 2 * Host.sideLength N, Cslib.GenericRAM.Signed.Fits (w - 2)
      ((2 * (Host.sideLength N * Host.sideLength N) + s + 1 : ℕ) : ℤ)) ∧
    Cslib.GenericRAM.Signed.Fits (w - 2) (2 * (V : ℤ) + 1) ∧
    Cslib.GenericRAM.Signed.Fits (w - 2) (-(2 * (V : ℤ) + 1)) ∧
    (∀ z : ℤ, |z| ≤ (V : ℤ) → Cslib.GenericRAM.Signed.Fits (w - 2) z) ∧
    Fits w (H + 3 * (Host.sideLength N * Host.sideLength N)) ∧
    Fits w (4 * V + 2) ∧ Fits w (4 * N + 4) ∧ Fits w (2 * V) := by
  let V := (n + 2) ^ envelopeExponent κ
  have hV : 1 ≤ V := Nat.one_le_pow _ _ (by omega)
  have ha := Host.area_le N
  have ht : Host.sideLength N ≤ N + 1 := Nat.add_le_add_right (Nat.sqrt_le_self N) 1
  have hm := envelope_margin κ n
  have hf := (margin_fits hw).mono (show w - 3 ≤ w by omega)
  have hsm {z : ℤ} (h0 : 0 ≤ z) (hz : z ≤ ((n + 2) ^ (envelopeExponent κ + 5) : ℕ)) :
      Cslib.GenericRAM.Signed.Fits (w - 2) z :=
    signed_margin hw z ((abs_of_nonneg h0).trans_le hz)
  refine ⟨fun s hs => hsm (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)),
    hsm (by positivity) (by exact_mod_cast (show 2 * V + 1 ≤ _ by omega)),
    signed_margin hw _ ((abs_neg _).trans_le
      ((abs_of_nonneg (by positivity)).trans_le (by exact_mod_cast (show 2 * V + 1 ≤ _ by omega)))),
    fun z hz => signed_margin hw z (hz.trans (Nat.cast_le.mpr (by omega))),
    hf.of_le (by omega), hf.of_le (by omega), hf.of_le (by omega), hf.of_le (by omega)⟩

end Cslib.Algorithms.WordRAM.ThreeSum.Decision
