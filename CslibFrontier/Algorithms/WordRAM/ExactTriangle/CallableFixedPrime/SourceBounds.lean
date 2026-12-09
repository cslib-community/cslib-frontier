/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime.Prefix
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime.Width
import CslibFrontier.Tactic.NatLog

/-!
# Initialized logarithmic admission and polynomial prefix support

The explicit positive logarithmic constant depends only on the original weight exponent.
Every wider native prefix has the same polynomial numerical/support envelope. These coarse
bounds cover the real computed modulus; the program does not allocate by clearing this envelope.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime

private theorem input_placement {n d g p A κ : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ A)
    (hd : d ≤ n) (hg : g ≤ n) (hp : p ≤ n) (hA : A ≤ (n + 2) ^ κ) :
    workspaceBase n ≤ (n + 2) ^ (12332 * (κ + 9) + 5) ∧
      inputWordBound n d g p values ≤ (n + 2) ^ (12332 * (κ + 9) + 5) := by
  let B := n + 2
  have hb : 2 ^ 1 ≤ B := by dsimp only [B]; omega
  have hn2 : n * n ≤ B ^ 2 := by
    have : n ≤ B ^ 1 := (pow_one B).symm ▸ Nat.le_add_right n 2
    nat_log
  have h8 : 8 ≤ B ^ 3 := by nat_log
  have hbase : workspaceBase n ≤ B ^ 5 := by
    have : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : workspaceBase n ≤ 8 * B ^ 2 := by dsimp only [workspaceBase]; omega
    nat_log
  have hM := windowSize_le_pow values hlen hv hd hg hp hA
  have h4 : 4 ≤ B ^ 2 := by nat_log
  exact ⟨by nat_log, (Nat.mul_le_mul h4 hM).trans (by nat_log)⟩

/-- All physical widths beyond a positive constant times log(n+2) admit the actual initialized
program. No weight exponent or width certificate is passed to the program. -/
theorem inputWidth_le_log {n d g p A κ : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ A)
    (hd : d ≤ n) (hg : g ≤ n) (hp : p ≤ n) (hA : A ≤ (n + 2) ^ κ) :
    inputWidth n d g p values ≤
      (24664 * (κ + 9) + 19) * Nat.clog 2 (n + 2) := by
  obtain ⟨hb, hP⟩ := input_placement values hlen hv hd hg hp hA
  have h := admissionWidth_le_log values hlen hv hd hg hp hA hb hP
  simpa only [inputWidth, show 12332 * (κ + 9) + (12332 * (κ + 9) + 5) + 14 =
    24664 * (κ + 9) + 19 by omega] using h

/-- Polynomial bound on the width-independent envelope that controls every initialized prefix. -/
theorem prefixBound_le_pow {n d g p A κ : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ A)
    (hd : d ≤ n) (hg : g ≤ n) (hp : p ≤ n) (hA : A ≤ (n + 2) ^ κ) :
    prefixBound n d g p values ≤ (n + 2) ^ (24664 * (κ + 9) + 20) := by
  obtain ⟨hb, hP⟩ := input_placement values hlen hv hd hg hp hA
  have h := wordBound_le_pow values hlen hv hd hg hp hA hb hP
  simpa only [prefixBound, show 12332 * (κ + 9) + (12332 * (κ + 9) + 5) + 15 =
    24664 * (κ + 9) + 20 by omega] using h

end Cslib.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime
