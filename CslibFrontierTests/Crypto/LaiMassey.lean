/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.Cipher.LaiMassey

/-!
# Tests for the Lai–Massey block cipher structure

Exercises `Cslib.Crypto.Protocols.Cipher.LaiMassey` over `ZMod 7`, `ZMod 11`, `ZMod 2`, and
`ZMod 4`: 4-round plain and orthomorphism-hardened encrypt/decrypt round-trips, plain
difference-invariant attacks (`L - R = const` across 4 nonlinear rounds), `x ↦ 2 * x`
orthomorphisms over `ZMod 7` and `ZMod 11`, exact `(7 : ℝ≥0∞)⁻¹` and `(11 : ℝ≥0∞)⁻¹` 1-round
difference uniformity, `ZMod 2` / `ZMod 4` orthomorphism impossibility, and the `σ = id`
non-orthomorphism failure (`PMF.pure` with mass `1`).
-/

public section

namespace CslibFrontierTests.Crypto.LaiMassey

open Cslib.Crypto.Protocols.Cipher.LaiMassey
open Cslib.Probability
open scoped ENNReal

/-- Nonlinear first round function over `ZMod 7`. -/
@[expose] def f7Round0 (x : ZMod 7) : ZMod 7 := x ^ 2 + 1

/-- Nonlinear second round function over `ZMod 7`. -/
@[expose] def f7Round1 (x : ZMod 7) : ZMod 7 := 3 * x ^ 3 + 2

/-- Nonlinear third round function over `ZMod 7`. -/
@[expose] def f7Round2 (x : ZMod 7) : ZMod 7 := x ^ 2 + 4 * x + 5

/-- Non-invertible constant fourth round function over `ZMod 7`. -/
@[expose] def f7Round3 (_x : ZMod 7) : ZMod 7 := 4

/-- Four-round list over `ZMod 7`. -/
@[expose] def fs7 : List (ZMod 7 → ZMod 7) := [f7Round0, f7Round1, f7Round2, f7Round3]

/-- Nonlinear first round function over `ZMod 11`. -/
@[expose] def f11Round0 (x : ZMod 11) : ZMod 11 := x ^ 2 + 3

/-- Nonlinear second round function over `ZMod 11`. -/
@[expose] def f11Round1 (x : ZMod 11) : ZMod 11 := 5 * x + x ^ 3

/-- Nonlinear third round function over `ZMod 11`. -/
@[expose] def f11Round2 (x : ZMod 11) : ZMod 11 := 2 * x ^ 2 + 7

/-- Non-invertible fourth round function over `ZMod 11`. -/
@[expose] def f11Round3 (x : ZMod 11) : ZMod 11 := x ^ 2

/-- Four-round list over `ZMod 11`. -/
@[expose] def fs11 : List (ZMod 11 → ZMod 11) := [f11Round0, f11Round1, f11Round2, f11Round3]

/-- Sample `ZMod 7` block. -/
@[expose] def b7 : Block (ZMod 7) := ⟨3, 1⟩

/-- Sample `ZMod 7` cipher output block for right-inverse check. -/
@[expose] def c7 : Block (ZMod 7) := ⟨6, 2⟩

/-- Sample `ZMod 11` block. -/
@[expose] def b11 : Block (ZMod 11) := ⟨8, 4⟩

/-- Executable `decide` tests over `ZMod 7` and `ZMod 11`: 4-round plain and
orthomorphism-hardened encrypt/decrypt round-trips, plain difference-invariant distinguisher, and
orthomorphism breaking the difference invariant. -/
example :
    (lmCipherInv fs7 (lmCipher fs7 b7) = b7 ∧
        lmCipher fs7 (lmCipherInv fs7 c7) = c7 ∧
        (lmCipher fs7 b7).left - (lmCipher fs7 b7).right = b7.left - b7.right ∧
        lmOrthoCipherInv (4 * ·) fs7 (lmOrthoCipher (2 * ·) fs7 b7) = b7 ∧
        lmOrthoCipher (2 * ·) fs7 (lmOrthoCipherInv (4 * ·) fs7 c7) = c7) ∧
      (lmRoundEquiv f7Round0) ((lmRoundEquiv f7Round0).symm b7) = b7 ∧
      (lmOrthoCipher (2 * ·) fs7 b7).left - (lmOrthoCipher (2 * ·) fs7 b7).right ≠
        b7.left - b7.right ∧
      lmCipherInv fs11 (lmCipher fs11 b11) = b11 ∧
      lmCipher fs11 (lmCipherInv fs11 b11) = b11 ∧
      (lmCipher fs11 b11).left - (lmCipher fs11 b11).right = b11.left - b11.right ∧
      lmOrthoCipherInv (6 * ·) fs11 (lmOrthoCipher (2 * ·) fs11 b11) = b11 ∧
      lmOrthoCipher (2 * ·) fs11 (lmOrthoCipherInv (6 * ·) fs11 b11) = b11 ∧
      (lmOrthoCipher (2 * ·) fs11 b11).left - (lmOrthoCipher (2 * ·) fs11 b11).right ≠
        b11.left - b11.right := by
  decide

/-- Exhaustive kernel-checked `ZMod 7` verification across all 49 input blocks `⟨l, r⟩`. -/
example :
    ∀ l r : ZMod 7,
      lmCipherInv fs7 (lmCipher fs7 ⟨l, r⟩) = ⟨l, r⟩ ∧
      lmCipher fs7 (lmCipherInv fs7 ⟨l, r⟩) = ⟨l, r⟩ ∧
      (lmCipher fs7 ⟨l, r⟩).left - (lmCipher fs7 ⟨l, r⟩).right = l - r ∧
      lmOrthoCipherInv (4 * ·) fs7 (lmOrthoCipher (2 * ·) fs7 ⟨l, r⟩) = ⟨l, r⟩ ∧
      lmOrthoCipher (2 * ·) fs7 (lmOrthoCipherInv (4 * ·) fs7 ⟨l, r⟩) = ⟨l, r⟩ := by
  decide +kernel

/-- Theorem-level exercise of all algebraic, `Equiv`, and `PMF` uniformity statements over `ZMod 7`
and `ZMod 11`, plus `ZMod 2` / `ZMod 4` impossibility and `σ = id` non-orthomorphism failure. -/
theorem laiMassey_laws_and_uniformity :
    (lmCipher fs7 c7).left - (lmCipher fs7 c7).right = c7.left - c7.right ∧
      (lmOrthoRoundEquiv (twoMulEquiv (by decide : Odd 7)) f7Round0).symm
        (lmOrthoRoundEquiv (twoMulEquiv (by decide : Odd 7)) f7Round0 b7) = b7 ∧
      twoMulEquiv (by decide : Odd 7) 4 = 1 ∧
      lmCipherInv fs7 (lmCipher fs7 b7) = b7 ∧
      lmCipher fs7 (lmCipherInv fs7 c7) = c7 ∧
      lmRoundInv f7Round1 (lmRound f7Round1 b7) = b7 ∧
      lmRound f7Round1 (lmRoundInv f7Round1 c7) = c7 ∧
      lmOrthoCipherInv (4 * ·) fs7 (lmOrthoCipher (2 * ·) fs7 b7) = b7 ∧
      lmOrthoCipher (2 * ·) fs7 (lmOrthoCipherInv (4 * ·) fs7 c7) = c7 ∧
      ((PMF.uniformOfFintype (ZMod 7)).map
        (fun t => (lmOrthoRound (2 * ·) (fun _ => t) b7).left -
          (lmOrthoRound (2 * ·) (fun _ => t) b7).right)) 5 = (7 : ℝ≥0∞)⁻¹ ∧
      ((PMF.uniformOfFintype (ZMod 11)).map
        (fun t => (lmOrthoRound (2 * ·) (fun _ => t) b11).left -
          (lmOrthoRound (2 * ·) (fun _ => t) b11).right)) 3 = (11 : ℝ≥0∞)⁻¹ ∧
      ((PMF.uniformOfFintype (ZMod 7)).map
        (fun t => (lmOrthoRound id (fun _ => t) b7).left -
          (lmOrthoRound id (fun _ => t) b7).right)) (b7.left - b7.right) = 1 ∧
      ((PMF.uniformOfFintype (ZMod 7)).map
        (fun t => (lmOrthoRound id (fun _ => t) b7).left -
          (lmOrthoRound id (fun _ => t) b7).right)) 0 = 0 ∧
      (¬ ∃ σ : ZMod 2 → ZMod 2, IsOrthomorphism σ) ∧
      (¬ ∃ σ : ZMod 4 → ZMod 4, IsOrthomorphism σ) := by
  have h7p : Nat.Prime 7 := by decide
  have h11p : Nat.Prime 11 := by decide
  have ho7 : IsOrthomorphism (fun x : ZMod 7 => 2 * x) :=
    isOrthomorphism_twoMul_of_prime h7p (by decide)
  have ho11 : IsOrthomorphism (fun x : ZMod 11 => 2 * x) :=
    isOrthomorphism_twoMul_of_prime h11p (by decide)
  have hu7 := map_lmOrthoRound_diff_uniform ho7 b7
  have hu11 := map_lmOrthoRound_diff_uniform ho11 b11
  have hplain := map_lmRound_diff_eq_pure b7
  have hlinv7 : Function.LeftInverse (fun x : ZMod 7 => 4 * x) (fun x : ZMod 7 => 2 * x) := by
    decide
  have hrinv7 : Function.RightInverse (fun x : ZMod 7 => 4 * x) (fun x : ZMod 7 => 2 * x) := by
    decide
  have hne : (0 : ZMod 7) ≠ b7.left - b7.right := by decide
  refine ⟨lmCipher_diff fs7 c7,
    (lmOrthoRoundEquiv (twoMulEquiv (by decide : Odd 7)) f7Round0).symm_apply_apply b7,
    by decide, lmCipherInv_lmCipher fs7 b7, lmCipher_lmCipherInv fs7 c7,
    lmRoundInv_lmRound f7Round1 b7, lmRound_lmRoundInv f7Round1 c7,
    lmOrthoCipherInv_lmOrthoCipher hlinv7 fs7 b7, lmOrthoCipher_lmOrthoCipherInv hrinv7 fs7 c7,
    ?_, ?_, ?_, ?_, no_orthomorphism_zmod2, no_orthomorphism_of_sum_ne_zero (by decide)⟩
  · rw [hu7, PMF.uniformOfFintype_apply, ZMod.card]
    norm_num
  · rw [hu11, PMF.uniformOfFintype_apply, ZMod.card]
    norm_num
  · change ((PMF.uniformOfFintype (ZMod 7)).map
        (fun t => (lmRound (fun _ => t) b7).left - (lmRound (fun _ => t) b7).right))
      (b7.left - b7.right) = 1
    rw [hplain, PMF.pure_apply]
    simp
  · change ((PMF.uniformOfFintype (ZMod 7)).map
        (fun t => (lmRound (fun _ => t) b7).left - (lmRound (fun _ => t) b7).right)) 0 = 0
    rw [hplain, PMF.pure_apply]
    simp [hne]

end CslibFrontierTests.Crypto.LaiMassey
