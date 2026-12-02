/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.NaccacheStern
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Naccache–Stern Higher-Residuosity Encryption

Executable and negative boundary witnesses for `Cslib.Crypto.NaccacheStern`:

1. **Executable `p = 7, q = 11, n = 77, s = ![3, 5], σ = 15, g = 2`:**
   - `ValidKey` verification and exhaustive CRT decryption over all `m : Fin 15`.
   - Homomorphic addition and scalar multiplication with wraparound modulo `15` (`11 + 9 ≡ 5`,
     `4 * 11 ≡ 14`).
   - Higher-residuosity cofactor test `(enc ... m r) ^ 4 = 1 ↔ 15 ∣ m`.
2. **Executable 3-prime CRT `p = 23, q = 31, n = 713, s = ![3, 5, 11], σ = 165, g = 3`:**
   - `ValidKey`, decryption across distinct messages, and homomorphic wraparound modulo `165`.
3. **Negative boundary witnesses:**
   - Plaintext wraparound at `m ≥ σ` (`15 ↦ 0`, `19 ↦ 4`).
   - Degenerate base `gBad = 2 ^ 3` (`gBad ^ (60 / 3) = 1`): violates `ValidKey` and collapses `5`
     to `0`.
   - Shared-prime obstruction (`p = 7, q = 13, s = ![3]`): `3` divides both `p - 1` and `q - 1`,
     so no `ValidKey` exists.
   - Repeated factor `s = ![3, 3]`: fails `ValidKey` and returns `dec ... = none`.
4. **Exact `PMF` rerandomization and homomorphic distribution witnesses:**
   - Plaintext mod-`15` equivalence, rerandomization invariance, and independent ciphertext product
     distribution equality over `(ZMod 77)ˣ`.
-/

public section

namespace CslibFrontierTests.Crypto.NaccacheStern

open Cslib Cslib.Crypto Cslib.Crypto.NaccacheStern Cslib.Probability

/-- Executable `(p = 7, q = 11, n = 77, s = ![3, 5], σ = 15, g = 2)` key validity, exhaustive
decryption over `Fin 15`, additive/scalar homomorphisms, and residuosity cofactor check. -/
theorem n77_valid_dec_homomorphic_and_residuosity_exec :
    let g : (ZMod (modulus 7 11))ˣ := ZMod.unitOfCoprime 2 (by decide)
    let r₁ : (ZMod (modulus 7 11))ˣ := ZMod.unitOfCoprime 3 (by decide)
    let r₂ : (ZMod (modulus 7 11))ˣ := ZMod.unitOfCoprime 5 (by decide)
    ValidKey 7 11 2 ![3, 5] g ∧
    msgModulus ![3, 5] = 15 ∧
    (∀ m : Fin 15, dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g m.val r₁) = some m.val) ∧
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 11 r₁ * enc 7 11 ![3, 5] g 9 r₂) = some 5 ∧
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 11 r₁ ^ 4) = some 14 ∧
    (enc 7 11 ![3, 5] g 0 r₁) ^ 4 = 1 ∧
    (enc 7 11 ![3, 5] g 7 r₁) ^ 4 ≠ 1 ∧
    (enc 7 11 ![3, 5] g 11 r₁ * enc 7 11 ![3, 5] g 4 r₂) ^ 4 = 1 := by
  decide +kernel

/-- Executable 3-prime CRT `(p = 23, q = 31, n = 713, s = ![3, 5, 11], σ = 165, g = 3)` key
validity, multi-factor decryption, and homomorphic wraparound modulo `165`. -/
theorem n713_three_primes_exec :
    let g : (ZMod (modulus 23 31))ˣ := ZMod.unitOfCoprime 3 (by decide)
    let r₁ : (ZMod (modulus 23 31))ˣ := ZMod.unitOfCoprime 5 (by decide)
    let r₂ : (ZMod (modulus 23 31))ˣ := ZMod.unitOfCoprime 7 (by decide)
    ValidKey 23 31 3 ![3, 5, 11] g ∧
    msgModulus ![3, 5, 11] = 165 ∧
    dec 23 31 ![3, 5, 11] g (enc 23 31 ![3, 5, 11] g 101 r₁) = some 101 ∧
    dec 23 31 ![3, 5, 11] g (enc 23 31 ![3, 5, 11] g 100 r₁ * enc 23 31 ![3, 5, 11] g 82 r₂) =
      some 17 ∧
    dec 23 31 ![3, 5, 11] g (enc 23 31 ![3, 5, 11] g 50 r₁ ^ 4) = some 35 := by
  decide +kernel

/-- Negative boundary witnesses: (1) plaintext wraparound at `m = 15, 19`; (2) degenerate base
`gBad = 2 ^ 3` fails `ValidKey` and collapses `m = 5` to `0`; (3) shared prime factor `3` dividing
both `7 - 1` and `13 - 1` makes `ValidKey` impossible; (4) duplicate prime factor `![3, 3]` fails
`ValidKey` and causes `dec` to return `none`. -/
theorem negative_boundary_witnesses :
    let g : (ZMod (modulus 7 11))ˣ := ZMod.unitOfCoprime 2 (by decide)
    let gBad : (ZMod (modulus 7 11))ˣ := g ^ 3
    let r : (ZMod (modulus 7 11))ˣ := ZMod.unitOfCoprime 3 (by decide)
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 15 r) = some 0 ∧
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 19 r) = some 4 ∧
    ¬ ValidKey 7 11 2 ![3, 5] gBad ∧
    dec 7 11 ![3, 5] gBad (enc 7 11 ![3, 5] gBad 5 r) = some 0 ∧
    (∀ u : (ZMod (modulus 7 13))ˣ, ¬ ValidKey 7 13 1 ![3] u) ∧
    ¬ ValidKey 7 11 2 ![3, 3] g ∧
    dec 7 11 ![3, 3] g (enc 7 11 ![3, 3] g 1 r) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro u
    exact not_validKey_of_dvd_both (p := 7) (q := 13) (k := 1) (s := ![3]) (g := u) 0
      (by decide) (by decide)
  · decide +kernel
  · decide +kernel

/-- Exact `PMF` plaintext reduction, rerandomization invariance, and homomorphic product
distribution equality for `(p = 7, q = 11, s = ![3, 5], g = 2)`. -/
theorem pmf_rerandomization_and_homomorphic_n77 :
    let g : (ZMod (modulus 7 11))ˣ := ZMod.unitOfCoprime 2 (by decide)
    ProbComp.eval (encProb 7 11 ![3, 5] g 19) =
      ProbComp.eval (encProb 7 11 ![3, 5] g 4) ∧
    ProbComp.eval (do
        let c ← encProb 7 11 ![3, 5] g 11
        rerand 7 11 ![3, 5] c) =
      ProbComp.eval (encProb 7 11 ![3, 5] g 11) ∧
    ProbComp.eval (do
        let c₁ ← encProb 7 11 ![3, 5] g 11
        let c₂ ← encProb 7 11 ![3, 5] g 9
        return c₁ * c₂) =
      ProbComp.eval (encProb 7 11 ![3, 5] g 5) := by
  intro g
  refine ⟨?_, ?_, ?_⟩
  · exact eval_encProb_eq_mod ![3, 5] g 19
  · exact eval_rerand_encProb ![3, 5] g 11
  · exact eval_encProb_mul_eq ![3, 5] g 11 9

end CslibFrontierTests.Crypto.NaccacheStern
