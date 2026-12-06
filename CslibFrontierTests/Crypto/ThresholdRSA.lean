/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.ThresholdRSA
import Mathlib.Data.ZMod.Basic

/-!
# Tests for practical threshold RSA signatures

Executable `decide` and `decide +kernel` tests and boundary/negative witnesses for
`Cslib.Crypto.Protocols.ThresholdRSA` (`k = 2, n = 3, Δ = 6, 4 * Δ² = 144`):

1. Exact integer Lagrange weights `lagrangeInt 3 S i` and integer polynomial interpolation at `0`
   across all three `2`-subsets `{0, 1}`, `{0, 2}`, `{1, 2}`.
2. `(ZMod 77)ˣ` (`φ(77) = 60`, `e = 7`, `d = 43`, `gcd(7, 144) = 1`) end-to-end test showing all
   three `2`-subsets recover `x ^ 43` passing `y ^ 7 = x` for both Shoup `2Δ`-scaled combination and
   single-`Δ` denominator-cleared combination, plus the Shoup safe-prime setting (`m = 15`,
   `φ(77) = 4 * m`, `e = 17`, even `d = 8`, `x = 3 ∉ Q_77`) where `y = 5` satisfies `y ^ 17 = x`
   even though `x ^ (17 * 8) ≠ x` and `y ≠ x ^ 8`.
3. Negative boundaries on `(ZMod 35)ˣ`: `e = 3` sharing factor `3` with `Δ = 6` breaks Bézout root
   extraction, a corrupted partial signature on `{0, 2}` breaks `w ^ 5 = x ^ 144` and extraction,
   and an under-threshold coalition `{0}` (`|S| = 1 < 2`) fails linear polynomial interpolation and
   single-`Δ` signature extraction.
-/

public section

namespace CslibFrontierTests.Crypto.ThresholdRSA

open Cslib.Crypto.Protocols.ThresholdRSA

/-- Exact `lagrangeInt 3 S i` values and integer interpolation at `0` for `f(X) = 5 + 7X` across
all three `2`-subsets of `Fin 3` (`3! = 6`). -/
theorem lagrangeInt_and_interp_decide :
    let S01 : Finset (Fin 3) := {0, 1}
    let S02 : Finset (Fin 3) := {0, 2}
    let S12 : Finset (Fin 3) := {1, 2}
    let share : Fin 3 → ℤ := fun i => 5 + 7 * ((i.val : ℤ) + 1)
    lagrangeInt 3 S01 0 = 12 ∧ lagrangeInt 3 S01 1 = -6 ∧
      lagrangeInt 3 S02 0 = 9 ∧ lagrangeInt 3 S02 2 = -3 ∧
      lagrangeInt 3 S12 1 = 18 ∧ lagrangeInt 3 S12 2 = -12 ∧
      ∑ i ∈ S01, lagrangeInt 3 S01 i * share i = 6 * 5 ∧
      ∑ i ∈ S02, lagrangeInt 3 S02 i * share i = 6 * 5 ∧
      ∑ i ∈ S12, lagrangeInt 3 S12 i * share i = 6 * 5 := by
  decide

/-- Concrete `(ZMod 77)ˣ` (`φ = 60, e = 7, d = 43`) Shoup and single-`Δ` threshold signing via
`decide +kernel`: all three `2`-subsets `{0, 1}`, `{0, 2}`, `{1, 2}` recover the exact same valid
RSA signature `x ^ 43` under `f(X) = 43 + 11X`. -/
theorem zmod77_all_subsets_decide :
    let x : (ZMod 77)ˣ := ⟨2, 39, by decide, by decide⟩
    let share : Fin 3 → ℤ := fun i => 43 + 11 * ((i.val : ℤ) + 1)
    let S01 : Finset (Fin 3) := {0, 1}
    let S02 : Finset (Fin 3) := {0, 2}
    let S12 : Finset (Fin 3) := {1, 2}
    let y01 := extractSig 7 144 (combineShoup 3 S01 (fun i => partialSigShoup 3 x (share i))) x
    let y02 := extractSig 7 144 (combineShoup 3 S02 (fun i => partialSigShoup 3 x (share i))) x
    let y12 := extractSig 7 144 (combineShoup 3 S12 (fun i => partialSigShoup 3 x (share i))) x
    let z01 := extractSig 7 6 (combineSingleDelta 3 S01 (fun i => x ^ share i)) x
    let z02 := extractSig 7 6 (combineSingleDelta 3 S02 (fun i => x ^ share i)) x
    let z12 := extractSig 7 6 (combineSingleDelta 3 S12 (fun i => x ^ share i)) x
    y01 ^ 7 = x ∧ y01 = x ^ 43 ∧
      y02 = y01 ∧ y12 = y01 ∧
      z01 ^ 7 = x ∧ z01 = x ^ 43 ∧
      z02 = z01 ∧ z12 = z01 := by
  decide +kernel

/-- Concrete safe-prime RSA `(ZMod 77)ˣ` witness (`N = 7 * 11`, `m = 3 * 5 = 15`, `φ(77) = 4 * 15`,
`e = 17`, even `d = 8`, `17 * 8 ≡ 1 [MOD 15]`, `x = 3 ∉ Q_77`): Shoup combination and extraction
across all three `2`-subsets produce `y = 5` with `y ^ 17 = 3`, even though `x ^ (17 * 8) ≠ x` and
`y ≠ x ^ 8`. -/
theorem zmod77_safe_prime_even_d_decide :
    let x : (ZMod 77)ˣ := ⟨3, 26, by decide, by decide⟩
    let share : Fin 3 → ℤ := fun i => 8 + 7 * ((i.val : ℤ) + 1)
    let S01 : Finset (Fin 3) := {0, 1}
    let S02 : Finset (Fin 3) := {0, 2}
    let S12 : Finset (Fin 3) := {1, 2}
    let y01 := extractSig 17 144 (combineShoup 3 S01 (fun i => partialSigShoup 3 x (share i))) x
    let y02 := extractSig 17 144 (combineShoup 3 S02 (fun i => partialSigShoup 3 x (share i))) x
    let y12 := extractSig 17 144 (combineShoup 3 S12 (fun i => partialSigShoup 3 x (share i))) x
    y01.val = 5 ∧ y01 ^ 17 = x ∧
      y02 = y01 ∧ y12 = y01 ∧
      x ^ (17 * 8) ≠ x ∧ y01 ≠ x ^ 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Negative boundaries: (1) `e = 3` shares factor `3` with `Δ = 6` and breaks `extractSig`;
(2) a corrupted partial signature on `{0, 2}` breaks `w ^ 5 = x ^ 144` and root extraction; and
(3) an under-threshold coalition `{0}` fails `6 * 5` interpolation and `x ^ 5` recovery. -/
theorem negative_boundary_witnesses :
    let x : (ZMod 35)ˣ := ⟨2, 18, by decide, by decide⟩
    let share : Fin 3 → ℤ := fun i => 5 + 7 * ((i.val : ℤ) + 1)
    let S02 : Finset (Fin 3) := {0, 2}
    let S0 : Finset (Fin 3) := {0}
    let sigsBad : Fin 3 → (ZMod 35)ˣ := fun i =>
      if i = 2 then partialSigShoup 3 x (share i) * x else partialSigShoup 3 x (share i)
    let wBad := combineShoup 3 S02 sigsBad
    let wSmall := combineSingleDelta 3 S0 (fun i => x ^ share i)
    (extractSig 3 144 (x ^ (144 : ℕ)) x) ^ 3 ≠ x ∧
      wBad ^ 5 ≠ x ^ 144 ∧
      (extractSig 5 144 wBad x) ^ 5 ≠ x ∧
      ∑ i ∈ S0, lagrangeInt 3 S0 i * share i ≠ 6 * 5 ∧
      extractSig 5 6 wSmall x ≠ x ^ 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end CslibFrontierTests.Crypto.ThresholdRSA
