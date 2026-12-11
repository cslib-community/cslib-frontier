/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Formula.SchattenInvolutionAndParity

/-!
# Boundary and Sharpness Tests for `SchattenInvolutionAndParity`

Checks boundary behaviors that are not stated as theorems in `SchattenInvolutionAndParity.lean`:
- `m = 0` boundary: `schattenTracePow 0 0 = Fintype.card β ≠ 0` (showing `0 < m` is essential in
  `schattenTracePow_zero_mat` and `schattenTracePow_eq_zero_iff`).
- `n = 1` sharpness boundary: on `parityOnes 1 × parityZeros 1`, every matrix with unit leaf
  restrictions satisfies `frobeniusSq Γ ≤ 1 < 2 * 1` (showing `2 ≤ n` is sharp in
  `parity_exact_frobenius_two_mul_n`).
- Concrete `n = 2` entry evaluation separating `trieDiff Γ 1` from `disagreementMask Γ 1` (showing
  the prefix condition strictly zeroes pairs disagreeing at coordinate `0`).
-/

namespace CslibFrontierTests.SchattenInvolutionAndParity

open Cslib Cslib.BitString Cslib.Circuits.Boolean
open scoped Matrix

/-- Boundary witness: `schattenTracePow 0` of the zero matrix equals the column count, so `0 < m`
is essential in `schattenTracePow_zero_mat` and `schattenTracePow_eq_zero_iff`. -/
example : schattenTracePow 0 (0 : Matrix (Fin 2) (Fin 3) ℤ) = 3 := by
  simp [schattenTracePow]

/-- Sharpness witness for `2 ≤ n` in `parity_exact_frobenius_two_mul_n`: at `n = 1`, `parityOnes 1`
and `parityZeros 1` are singletons `{1}` and `{0}`, so `restrictLeaf Γ 0 true = Γ` and every matrix
with leaf Frobenius norm `≤ 1` has `frobeniusSq Γ ≤ 1 < 2 * 1`. -/
example (Γ : Matrix (parityOnes 1) (parityZeros 1) ℤ)
    (hM : ∀ (i : Fin 1) (c : Bool), frobeniusSq (restrictLeaf Γ i c) ≤ 1) :
    frobeniusSq Γ ≤ 1 := by
  have ha : ∀ a : parityOnes 1, a.val 0 = true := by decide
  have hb : ∀ b : parityZeros 1, b.val 0 = false := by decide
  have heq : restrictLeaf Γ 0 true = Γ := by
    ext a b
    simp [restrictLeaf, ha a, hb b]
  simpa only [heq] using hM 0 true

/-- Direct entry-level separation between `trieDiff Γ 1` and `disagreementMask Γ 1` on `n = 2`:
for `A = {11}` and `B = {00}`, the pair `(11, 00)` disagrees at both coordinates `0` and `1`, so
`disagreementMask Γ 1` keeps entry `1` while `trieDiff Γ 1` zeroes it out. -/
example :
    let a0 : BitString 2 := fun _ => true
    let b0 : BitString 2 := fun _ => false
    let A : Finset (BitString 2) := {a0}
    let B : Finset (BitString 2) := {b0}
    let Γ : Matrix A B ℤ := fun _ _ => 1
    let a : A := ⟨a0, Finset.mem_singleton_self a0⟩
    let b : B := ⟨b0, Finset.mem_singleton_self b0⟩
    disagreementMask Γ 1 a b = 1 ∧ trieDiff Γ 1 a b = 0 := by
  decide

end CslibFrontierTests.SchattenInvolutionAndParity
