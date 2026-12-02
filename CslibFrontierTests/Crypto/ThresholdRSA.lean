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
2. `(ZMod 35)ˣ` (`φ(35) = 24`, `e = 5`, `d = 5`, `gcd(5, 144) = 1`) and `(ZMod 77)ˣ`
   (`φ(77) = 60`, `e = 7`, `d = 43`, `gcd(7, 144) = 1`) end-to-end tests showing all three
   `2`-subsets recover `x ^ d` passing `y ^ e = x` for Shoup `2Δ`-scaled combination (and
   single-`Δ` combination on `{0, 1}` and `{1, 2}` over `(ZMod 35)ˣ`).
3. Negative boundaries: `e = 3` sharing a factor with `Δ = 6` fails coprimality and breaks root
   extraction; a corrupted partial signature on `{0, 2}` breaks `w ^ e = x ^ (4 * Δ²)`; and an
   under-threshold coalition `{0}` (`|S| = 1 < 2`) fails linear polynomial interpolation and
   Desmedt–Frankel signature extraction.
-/

public section

namespace CslibFrontierTests.Crypto.ThresholdRSA

open Cslib.Crypto.Protocols.ThresholdRSA

/-- Exact `lagrangeInt 3 S i` values and integer interpolation at `0` for `f(X) = 5 + 7X` across
all three `2`-subsets of `Fin 3` (`delta 3 = 6`). -/
theorem lagrangeInt_and_interp_decide :
    let S01 : Finset (Fin 3) := {0, 1}
    let S02 : Finset (Fin 3) := {0, 2}
    let S12 : Finset (Fin 3) := {1, 2}
    let share : Fin 3 → ℤ := fun i => 5 + 7 * ((i.val : ℤ) + 1)
    delta 3 = 6 ∧
      lagrangeInt 3 S01 0 = 12 ∧ lagrangeInt 3 S01 1 = -6 ∧
      lagrangeInt 3 S02 0 = 9 ∧ lagrangeInt 3 S02 2 = -3 ∧
      lagrangeInt 3 S12 1 = 18 ∧ lagrangeInt 3 S12 2 = -12 ∧
      ∑ i ∈ S01, lagrangeInt 3 S01 i * share i = 6 * 5 ∧
      ∑ i ∈ S02, lagrangeInt 3 S02 i * share i = 6 * 5 ∧
      ∑ i ∈ S12, lagrangeInt 3 S12 i * share i = 6 * 5 := by
  decide

/-- Concrete `(ZMod 35)ˣ` (`φ = 24, e = 5, d = 5`) Shoup and Desmedt–Frankel threshold signing
via `decide +kernel`: all three `2`-subsets `{0, 1}`, `{0, 2}`, `{1, 2}` produce the exact same
valid signature `x ^ 5` under linear sharing polynomial `f(X) = 5 + 7X`. -/
theorem zmod35_all_subsets_decide :
    let x : (ZMod 35)ˣ := ⟨2, 18, by decide, by decide⟩
    let share : Fin 3 → ℤ := fun i => 5 + 7 * ((i.val : ℤ) + 1)
    let S01 : Finset (Fin 3) := {0, 1}
    let S02 : Finset (Fin 3) := {0, 2}
    let S12 : Finset (Fin 3) := {1, 2}
    let wS01 := combineShoup 3 S01 (fun i => partialSigShoup 3 x (share i))
    let wS02 := combineShoup 3 S02 (fun i => partialSigShoup 3 x (share i))
    let wS12 := combineShoup 3 S12 (fun i => partialSigShoup 3 x (share i))
    let y01 := extractSig 5 144 wS01 x
    let y02 := extractSig 5 144 wS02 x
    let y12 := extractSig 5 144 wS12 x
    let wD01 := combineDF 3 S01 (fun i => partialSigDF x (share i))
    let wD12 := combineDF 3 S12 (fun i => partialSigDF x (share i))
    let z01 := extractSig 5 6 wD01 x
    let z12 := extractSig 5 6 wD12 x
    Nat.Coprime 5 (4 * (Nat.factorial 3) ^ 2) ∧
      y01 ^ 5 = x ∧ y01 = x ^ 5 ∧
      y02 = y01 ∧ y12 = y01 ∧
      z01 ^ 5 = x ∧ z01 = x ^ 5 ∧ z12 = x ^ 5 := by
  decide +kernel

/-- Concrete `(ZMod 77)ˣ` (`φ = 60, e = 7, d = 43`) Shoup threshold signing via `decide +kernel`:
all three `2`-subsets recover `x ^ 43` passing `y ^ 7 = x` under `f(X) = 43 + 11X`. -/
theorem zmod77_all_subsets_decide :
    let x : (ZMod 77)ˣ := ⟨2, 39, by decide, by decide⟩
    let share : Fin 3 → ℤ := fun i => 43 + 11 * ((i.val : ℤ) + 1)
    let S01 : Finset (Fin 3) := {0, 1}
    let S02 : Finset (Fin 3) := {0, 2}
    let S12 : Finset (Fin 3) := {1, 2}
    let y01 := extractSig 7 144 (combineShoup 3 S01 (fun i => partialSigShoup 3 x (share i))) x
    let y02 := extractSig 7 144 (combineShoup 3 S02 (fun i => partialSigShoup 3 x (share i))) x
    let y12 := extractSig 7 144 (combineShoup 3 S12 (fun i => partialSigShoup 3 x (share i))) x
    Nat.Coprime 7 (4 * (Nat.factorial 3) ^ 2) ∧
      y01 ^ 7 = x ∧ y01 = x ^ 43 ∧
      y02 = y01 ∧ y12 = y01 := by
  decide +kernel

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
    let wDFSmall := combineDF 3 S0 (fun i => partialSigDF x (share i))
    ¬ Nat.Coprime 3 (4 * (Nat.factorial 3) ^ 2) ∧
      ¬ Nat.Coprime 3 (Nat.factorial 3) ∧
      (extractSig 3 144 (x ^ (144 : ℕ)) x) ^ 3 ≠ x ∧
      wBad ^ 5 ≠ x ^ 144 ∧
      (extractSig 5 144 wBad x) ^ 5 ≠ x ∧
      ∑ i ∈ S0, lagrangeInt 3 S0 i * share i ≠ 6 * 5 ∧
      extractSig 5 6 wDFSmall x ≠ x ^ 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end CslibFrontierTests.Crypto.ThresholdRSA
