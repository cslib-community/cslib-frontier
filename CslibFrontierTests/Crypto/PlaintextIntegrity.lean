/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.PlaintextIntegrity
import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
import CslibFrontier.Crypto.Computational.Encryption.RealIdealAE

/-!
# Tests for chosen-ciphertext security with plaintext integrity

Checks for `CslibFrontier.Crypto.Computational.Encryption.PlaintextIntegrity`:
* `prfEncryptThenMAC` from a PRF satisfies `RealIdealAE` (nonvacuity witness linked from
  `assumptions.md`);
* concrete collision-term checks for a zero-query CI adversary (`0`) and a one-query CI adversary
  (`1 / 2ⁿ`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PlaintextIntegrity

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

-- Encrypt-then-MAC built from a PRF satisfies the fixed-length real/ideal characterization.
example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    (prfEncryptThenMAC family hprf.polyTime hprf.length_eq).RealIdealAE :=
  (SymmetricCipher.realIdealAE_iff_indcca_and_encForge _).mpr
    ⟨hprf.indcca_prfEncryptThenMAC, hprf.authenticatedEncryption_prfEncryptThenMAC.2.encForge⟩

/-- A CI adversary that asks nothing and outputs the empty ciphertext. -/
private def silentAdversary : CIAdversary :=
  fun _ _ => pure []

-- With no encryption queries the collision term of the bound vanishes.
example (E : SymmetricCipher) (ctBound : ℕ → ℕ) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Game.succProbability (ProbComp.eval (E.ciGame silentAdversary n)) : ℝ) ≤
      (Game.succProbability (ProbComp.eval (E.encForgeGame
        (SymmetricCipher.ciToRandEncForgeAdversary ctBound (fun _ => 0) silentAdversary) n)) : ℝ) +
      (Game.advantage
        (ProbComp.eval (E.ccaGame
          (SymmetricCipher.ciToCCAAdversary ctBound (fun _ => 0) silentAdversary) false n))
        (ProbComp.eval (E.ccaGame
          (SymmetricCipher.ciToCCAAdversary ctBound (fun _ => 0) silentAdversary) true n)) :
          ℝ) := by
  simpa using SymmetricCipher.succProbability_ciGame_le_encForge_add_indcca E ctBound
    (fun _ => 0) silentAdversary n (.pure _ _) hctBound

/-- A CI adversary that asks for an encryption of the all-zero `n`-bit message and outputs at most
`n` bits of the reply as its forgery. -/
private def replayAdversary : CIAdversary :=
  fun n _ => List.take n <$> ProbOracleComp.query ((), List.replicate n false)

private theorem isQueryBounded_replayAdversary (n : ℕ) :
    (replayAdversary n []).IsQueryBounded 1 := by
  simpa [replayAdversary, map_eq_bind_pure_comp] using
    (ProbOracleComp.IsQueryBounded.query ((), List.replicate n false)).bind fun _ => .pure _ 0

-- With one encryption query the collision term of the bound is `1 / 2ⁿ`.
example (E : SymmetricCipher) (ctBound : ℕ → ℕ) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Game.succProbability (ProbComp.eval (E.ciGame replayAdversary n)) : ℝ) ≤
      (Game.succProbability (ProbComp.eval (E.encForgeGame
        (SymmetricCipher.ciToRandEncForgeAdversary ctBound (fun _ => 1) replayAdversary) n)) : ℝ) +
      (Game.advantage
        (ProbComp.eval (E.ccaGame
          (SymmetricCipher.ciToCCAAdversary ctBound (fun _ => 1) replayAdversary) false n))
        (ProbComp.eval (E.ccaGame
          (SymmetricCipher.ciToCCAAdversary ctBound (fun _ => 1) replayAdversary) true n)) :
          ℝ) +
      1 / 2 ^ n := by
  simpa using SymmetricCipher.succProbability_ciGame_le_encForge_add_indcca E ctBound
    (fun _ => 1) replayAdversary n (isQueryBounded_replayAdversary n) hctBound

end CslibFrontierTests.Crypto.PlaintextIntegrity
