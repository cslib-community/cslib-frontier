/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RSASignatureAttacks
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for Attacks on Unhashed RSA Signatures

Exercises `RSASignatureAttacks` on `N = 33` and the even modulus `N = 6`:
1. Blinding/unblinding arithmetic, non-unit signing, and exact uniform-unit universal forger
   failure probabilities (`1 / 20` mod `33`, `1 / 2` mod `6`).
2. Failing-hypothesis and convention boundaries (P1–P8): out-of-range signature rejection,
   non-unit / `N = 0` blinding failure, `r = 1` freshness loss, non-unit fixed points, non-fresh
   multiplicative query, wrong product, and `H m ≥ N` reduction modulo `N`.
-/

namespace CslibFrontierTests.Crypto.RSASignatureAttacks

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

private def rsa33 : RSADesc :=
  { p := 3, q := 11, e := 3, d := 7, hp := by norm_num, hq := by norm_num, hpq := by decide,
    he := by decide, hed := by decide }

private def rsa6 : RSADesc :=
  { p := 2, q := 3, e := 3, d := 1, hp := by norm_num, hq := by norm_num, hpq := by decide,
    he := by decide, hed := by decide }

/-! ### 1. Concrete arithmetic, uniform-unit failure probabilities, and multiplicative forgeries -/

example :
    rsaInvert 33 7 4 = 16 ∧
    (unhashedRSASignature rsa33).verify rsa33.publicKey 4 16 = true ∧
    rsaBlind 33 3 4 2 = 32 ∧
    rsaUnblind 33 2 32 = 16 ∧
    rsaBlind 33 3 4 32 = 29 ∧
    rsaNonUnitRoot 33 3 3 = 9 ∧
    rsaNonUnitRoot 33 3 4 = 1 ∧
    rsaEval 33 3 (16 + 33) = 4 % 33 ∧
    (unhashedRSASignature rsa33).verify rsa33.publicKey 4 (16 + 33) = false ∧
    (¬ Nat.Coprime 3 33 ∧
      rsaEval 33 3 (rsaUnblind 33 3 (rsaInvert 33 7 (rsaBlind 33 3 4 3))) ≠ 4 % 33) ∧
    (Nat.Coprime 1 0 ∧ rsaEval 0 1 5 = rsaBlind 0 1 5 1 ∧
      rsaEval 0 1 (rsaUnblind 0 1 5) ≠ 5 % 0) ∧
    (unhashedRSASignature rsa33).verify rsa33.publicKey 4
      (rsaUnblind 33 1 (rsaInvert 33 7 (rsaBlind 33 3 4 1))) = true ∧
    (∀ r < 6, Nat.Coprime r 6 → rsaBlind 6 3 3 r = 3) ∧
    (Nat.Coprime 23 33 ∧ ¬ 23 ≡ 1 [MOD 33] ∧ rsaBlind 33 3 3 23 = 3) ∧
    rsaEval 33 3 (rsaInvert 33 7 2 * rsaInvert 33 7 5 % 33) ≠ 11 % 33 ∧
    (rsaSignature rsa33 fun m : ℕ => m).verify rsa33.publicKey 37 (rsaInvert 33 7 37) = true := by
  unfold rsaUnblind rsaNonUnitRoot BinaryGcd.modInv
  decide

example :
    ProbComp.eval ((unhashedRSASignature rsa33).eufCmaExperiment fun _ =>
      unhashedRSAUniversalForger rsa33.publicKey 4
        ((fun u => (rsa33.unitResidue u : ℕ)) <$> ProbComp.uniform (ZMod rsa33.modulus)ˣ)) false =
      (20 : ENNReal)⁻¹ ∧
    ProbComp.eval ((unhashedRSASignature rsa6).eufCmaExperiment fun _ =>
      unhashedRSAUniversalForger rsa6.publicKey 5
        ((fun u => (rsa6.unitResidue u : ℕ)) <$> ProbComp.uniform (ZMod rsa6.modulus)ˣ)) false =
      (2 : ENNReal)⁻¹ := by
  constructor
  · rw [eval_eufCmaExperiment_unhashedRSAUniversalForger_uniform rsa33 (m := 4) (by decide)]
    have h : Nat.totient rsa33.modulus = 20 := by decide
    rw [h, Nat.cast_ofNat]
  · rw [eval_eufCmaExperiment_unhashedRSAUniversalForger_uniform rsa6 (m := 5) (by decide)]
    have h : Nat.totient rsa6.modulus = 2 := by decide
    rw [h, Nat.cast_ofNat]

/-! ### 2. Freshness boundaries (`r = 1`, duplicate query, and `H m ≥ N` alias) -/

example :
    ProbComp.eval ((unhashedRSASignature rsa33).eufCmaExperiment
      fun _ => unhashedRSAUniversalForger rsa33.publicKey 4 (pure 1)) = PMF.pure false ∧
    ProbComp.eval ((rsaSignature rsa33 fun m : ℕ => m).eufCmaExperiment
      fun pk => rsaMultiplicativeForger pk 4 1 4) = PMF.pure false ∧
    ProbComp.eval ((rsaSignature rsa33 fun m : ℕ => m).eufCmaExperiment
      fun pk => rsaMultiplicativeForger pk 37 1 4) = PMF.pure true := by
  refine ⟨?_, ?_, eval_eufCmaExperiment_rsaMultiplicativeForger rsa33 _ (by decide) (by decide)
    (by decide)⟩
  · rw [eval_eufCmaExperiment_unhashedRSAUniversalForger rsa33 (m := 4) (by decide) (pure 1)
      (by simp)]
    simp [Nat.ModEq]
  · simp [forgeExperiment, ProbOracleComp.runLogWith, rsaMultiplicativeForger, rsaSignature,
      freshMessage]

end CslibFrontierTests.Crypto.RSASignatureAttacks
