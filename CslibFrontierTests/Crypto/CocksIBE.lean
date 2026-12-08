/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.CocksIBE

/-!
# Tests for Cocks Quadratic-Residuosity IBE

Executable `decide` and kernel-reduced `jacobiSym` witnesses over the Blum modulus `n = 21 = 3 * 7`
(`3 % 4 = 3`, `7 % 4 = 3`) covering:

1. **Positive-square identity (`a = 4 = 2 ^ 2`)**: mask Jacobi symbols (`u17 ↦ 1`, `u8 ↦ -1`) and
   decryption via `decryptPair 21 true 2` on both bit signs (with non-unit-guard mask `u4` in the
   unused second branch).
2. **Negative-square Blum sign-flip (`a = 5`, `jacobiSym 5 21 = 1`, `5` QNR, `-5 = 16 = 4 ^ 2`)**:
   exhaustively verifying `5` has no square root mod `21`, while `decryptPair 21 false 4` recovers
   both `u1 ↦ 1` and `u13 ↦ -1`.
3. **Failure boundaries**: degenerate `t = -r` (`0` collapse), partial-CRT failure where `u4` is a
   unit with `u4 ≠ -2` mod `21` yet `4 ≡ -2 (mod 3)` collapses `jacobiSym` to `0 ≠ 1`, and
   wrong-branch decryption (`usePos = true` on `a = 5` with `r = 4`).
-/

public section

namespace CslibFrontierTests.Crypto.CocksIBE

open Cslib.Crypto.CocksIBE

/-- Construct a unit in `(ZMod 21)ˣ` from inverse residues. -/
@[expose] def unit21 (k inv : ℕ) (hk : (k : ZMod 21) * (inv : ZMod 21) = 1) : (ZMod 21)ˣ :=
  ⟨k, inv, hk, by rw [mul_comm]; exact hk⟩

/-- Unit `1` in `(ZMod 21)ˣ` (`jacobiSym = 1`). -/
@[expose] def u1 : (ZMod 21)ˣ := unit21 1 1 (by decide)

/-- Unit `2` in `(ZMod 21)ˣ` (`2 ^ 2 = 4`). -/
@[expose] def u2 : (ZMod 21)ˣ := unit21 2 11 (by decide)

/-- Unit `4` in `(ZMod 21)ˣ` (`jacobiSym = 1`, yet `4 ≡ -2 (mod 3)`). -/
@[expose] def u4 : (ZMod 21)ˣ := unit21 4 16 (by decide)

/-- Unit `8` in `(ZMod 21)ˣ` (`jacobiSym = -1`). -/
@[expose] def u8 : (ZMod 21)ˣ := unit21 8 8 (by decide)

/-- Unit `13` in `(ZMod 21)ˣ` (`jacobiSym = -1`). -/
@[expose] def u13 : (ZMod 21)ˣ := unit21 13 13 (by decide)

/-- Unit `17` in `(ZMod 21)ˣ` (`jacobiSym = 1`). -/
@[expose] def u17 : (ZMod 21)ˣ := unit21 17 5 (by decide)

/-- Blum modulus `21 = 3 * 7`: mask Jacobi symbols (`u17 ↦ 1`, `u8 ↦ -1`, `u1 ↦ 1`, `u13 ↦ -1`),
positive-square (`a = 4 = 2 ^ 2`, with `u4` in the unused branch) and negative-square (`a = 5`,
`-5 = 4 ^ 2`) decryption, plus exhaustive verification that `5` is a QNR mod `21`. -/
theorem blum21_encrypt_decrypt_decide :
    jacobiSym u17.val.val 21 = 1 ∧
      jacobiSym u8.val.val 21 = -1 ∧
      jacobiSym u1.val.val 21 = 1 ∧
      jacobiSym u13.val.val 21 = -1 ∧
      jacobiSym (5 : ℤ) 21 = 1 ∧
      (∀ x : ZMod 21, x ^ 2 ≠ 5) ∧
      (4 : ZMod 21) ^ 2 = -(5 : ZMod 21) ∧
      decryptPair 21 true 2 (encryptPair (4 : ZMod 21) u17 u4) = 1 ∧
      decryptPair 21 true 2 (encryptPair (4 : ZMod 21) u8 u4) = -1 ∧
      decryptPair 21 false 4 (encryptPair (5 : ZMod 21) u1 u1) = 1 ∧
      decryptPair 21 false 4 (encryptPair (5 : ZMod 21) u1 u13) = -1 := by
  simp only [decryptPair, encryptPair, Bool.false_eq_true, ↓reduceIte]
  rw [show (u17.val.val : ℤ) = 17 by decide,
    show (u8.val.val : ℤ) = 8 by decide,
    show (u1.val.val : ℤ) = 1 by decide,
    show (u13.val.val : ℤ) = 13 by decide,
    show (encryptBit (4 : ZMod 21) u17 + 2 * 2).val = 20 by decide,
    show (encryptBit (4 : ZMod 21) u8 + 2 * 2).val = 2 by decide,
    show (encryptBit (-5 : ZMod 21) u1 + 2 * 4).val = 4 by decide,
    show (encryptBit (-5 : ZMod 21) u13 + 2 * 4).val = 19 by decide]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Failure and partial-CRT boundaries over `ZMod 21`: (1) `t = -u2` collapses
`encryptBit 4 t + 4` and its Jacobi symbol to `0`; (2) unit `u4 ≠ -2 (mod 21)` satisfies
`4 ≡ -2 (mod 3)`, so `1 + 2 * u4⁻¹` fails to be a unit and collapses `jacobiSym` to `0` instead of
`jacobiSym 4 21 = 1`; (3) feeding `r = 4` (`r ^ 2 = -5`) to the positive branch on `a = 5` fails
decryption. -/
theorem blum21_failure_boundaries_decide :
    encryptBit (4 : ZMod 21) (-u2) + 2 * (u2 : ZMod 21) = 0 ∧
      jacobiSym (encryptBit (4 : ZMod 21) (-u2) + 2 * (u2 : ZMod 21)).val 21 = 0 ∧
      (u4 : ZMod 21) ≠ -2 ∧
      ¬ IsUnit (1 + (2 : ZMod 21) * (u4⁻¹ : (ZMod 21)ˣ)) ∧
      jacobiSym u4.val.val 21 = 1 ∧
      jacobiSym (encryptBit (4 : ZMod 21) u4 + 2 * 2).val 21 = 0 ∧
      decryptPair 21 true 4 (encryptPair (5 : ZMod 21) u1 u1) ≠ jacobiSym u1.val.val 21 := by
  refine ⟨by decide, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · rw [show (encryptBit (4 : ZMod 21) (-u2) + 2 * (u2 : ZMod 21)).val = 0 by decide]
    decide +kernel
  · intro ⟨u, hu⟩
    have hzero : ((1 + (2 : ZMod 21) * (u4⁻¹ : (ZMod 21)ˣ)) : ZMod 21) * (7 : ZMod 21) = 0 := by
      decide
    rw [← hu] at hzero
    have h7 : (7 : ZMod 21) = 0 := by
      calc (7 : ZMod 21) = (u⁻¹ : (ZMod 21)ˣ) * ((u : ZMod 21) * 7) := by simp
        _ = 0 := by rw [hzero, mul_zero]
    exact (by decide : (7 : ZMod 21) ≠ 0) h7
  · rw [show u4.val.val = 4 by decide]
    decide +kernel
  · rw [show (encryptBit (4 : ZMod 21) u4 + 2 * 2).val = 9 by decide]
    decide +kernel
  · simp only [decryptPair, encryptPair, ↓reduceIte]
    rw [show (encryptBit (5 : ZMod 21) u1 + 2 * 4).val = 14 by decide,
      show u1.val.val = 1 by decide]
    decide +kernel

end CslibFrontierTests.Crypto.CocksIBE
