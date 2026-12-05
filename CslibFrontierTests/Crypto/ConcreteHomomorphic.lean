/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Concrete
import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Concrete

/-!
# Concrete security and non-vacuity tests for GSW and leveled homomorphic encryption

Positive concrete instantiations and non-vacuity refutations for:

1. **GSW (`Homomorphic/GSW/Concrete.lean`)**:
   * Unconditional uniform-public-matrix statistical hiding
     (`gswUniformPublicGame_indistinguishableWithin` and
     `gswUniformEnsemble_indistinguishableWithin`) with explicit `hidingError (n k) (m k) (w k)`,
     plus unconditional asymptotic convergence (`gswUniformEnsemble_indistinguishable`) at
     `n k = 1, w k = 1, m k = 2 * k + 2`.
   * Test-local zero-sample non-vacuity refutation (`n = 0, m = 0, w = 1`, advantage `1 > 1 / 2`).
   * Parametric finite-transfer checks for `gswINDCPA_indistinguishableWithin_of_reduction_le` and
     `gswLeveledINDCPA_indistinguishableWithin_of_reduction_le`.
2. **Leveled FHE (`Homomorphic/Leveled/Concrete.lean`)**:
   * Numeric check of `flatLeveled_loss_lt` at `depth = 2, capacity = 2, attempts = 3`.
   * Parametric finite-transfer checks for `flatLeveledFHE_indistinguishableWithin_of_reduction_le`
     and `leveledFHE_mul_indistinguishableWithin_of_reduction_le`.
   * Test-local non-vacuity refutation on a plaintext-leaking toy encryption scheme
     (`advantage = 1 > 1 / 2`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteHomomorphic

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Homomorphic Cslib.Crypto.Homomorphic.GSW Cslib.Crypto.Homomorphic.Leveled
open scoped NNReal

/-! ### 1. Unconditional GSW uniform statistical hiding & zero-sample refutation -/

example :
    Game.IndistinguishableWithin
      (fun adv k => uniformPublicGame (n := 1) (m := 2 * k + 2) (w := 1) (adv k).1 (adv k).2 false)
      (fun adv k => uniformPublicGame (n := 1) (m := 2 * k + 2) (w := 1) (adv k).1 (adv k).2 true)
      (fun (_ : ℕ) (_ : Unit) (_ : UniformHidingAdv (fun _ => 1) (fun k => 2 * k + 2)
        (fun _ => 1) (fun _ => Unit)) => True)
      (fun k _ => hidingError 1 (2 * k + 2) 1) :=
  gswUniformPublicGame_indistinguishableWithin (fun _ => 1) (fun k => 2 * k + 2)
    (fun _ => 1) (fun _ => Unit) (fun _ _ _ => True)

example :
    Game.Indistinguishable
      (fun adv k => Encryption.publicKeyGame
        (LWE.uniformEnsemble (fun _ => 1) (fun k => 2 * k + 2) (fun _ => 1) k)
        (fun j => encryptSerialized 1 (2 * j + 2) 1) adv false k)
      (fun adv k => Encryption.publicKeyGame
        (LWE.uniformEnsemble (fun _ => 1) (fun k => 2 * k + 2) (fun _ => 1) k)
        (fun j => encryptSerialized 1 (2 * j + 2) 1) adv true k)
      (fun _ => True) :=
  gswUniformEnsemble_indistinguishable (fun _ => 1) (fun k => 2 * k + 2) (fun _ => 1)
    (.const 1) (.const 1) (Filter.Eventually.of_forall fun k => by omega) (fun _ => True)

private noncomputable def zeroSampleAdv :
    UniformHidingAdv (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => Unit) :=
  fun _ =>
    (fun _ => PMF.pure ((false, true), ()),
     fun _ ct => PMF.pure (ct (0, 0) (0, 0)))

example :
    ¬ Game.IndistinguishableWithin
      (fun (adv : UniformHidingAdv (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => Unit)) k =>
        uniformPublicGame (adv k).1 (adv k).2 false)
      (fun adv k => uniformPublicGame (adv k).1 (adv k).2 true)
      (fun (_ : ℕ) (_ : Unit) (_ : UniformHidingAdv (fun _ => 0) (fun _ => 0) (fun _ => 1)
        (fun _ => Unit)) => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro h
  have hle := h 0 () zeroSampleAdv trivial
  dsimp only at hle
  have hf : uniformPublicGame (zeroSampleAdv 0).1 (zeroSampleAdv 0).2 false = PMF.pure false := by
    simp [uniformPublicGame, zeroSampleAdv, encryptWithCoins, flattenMatrix, recomposeMatrix,
      bitCompose, decomposeMatrix, bitDecomp]
  have ht : uniformPublicGame (zeroSampleAdv 0).1 (zeroSampleAdv 0).2 true = PMF.pure true := by
    simp [uniformPublicGame, zeroSampleAdv, encryptWithCoins, flattenMatrix, recomposeMatrix,
      bitCompose, decomposeMatrix, bitDecomp]
  rw [hf, ht, Game.advantage_pure_false_left] at hle
  simp [Game.succProbability] at hle

/-! ### 2. Parametric GSW & Leveled GSW finite transfers (cleanly separated premises) -/

example
    (Within : ℕ → ℕ → Encryption.Adversary → Prop)
    (εLWE : ℕ → ℕ → ℝ≥0)
    (hLWE : ∀ k r adv, Within k r adv →
      Game.advantage
        (distinguishingGame (LWE.realEnsemble (fun _ => 1) (fun j => 2 * j + 2) (fun _ => 1)
          (fun _ => LWE.noiseLaw 1 1) k)
          (lweDistinguisher (fun _ => 1) (fun j => 2 * j + 2) (fun _ => 1) adv k))
        (distinguishingGame (LWE.uniformEnsemble (fun _ => 1) (fun j => 2 * j + 2) (fun _ => 1) k)
          (lweDistinguisher (fun _ => 1) (fun j => 2 * j + 2) (fun _ => 1) adv k)) ≤ εLWE k r) :
    Game.IndistinguishableWithin
      (fun adv k => ProbComp.eval (Encryption.game
        (fun j => LWE.keyGenSerialized 1 (2 * j + 2) 1 1)
        (fun j => encryptSerialized 1 (2 * j + 2) 1) adv false k))
      (fun adv k => ProbComp.eval (Encryption.game
        (fun j => LWE.keyGenSerialized 1 (2 * j + 2) 1 1)
        (fun j => encryptSerialized 1 (2 * j + 2) 1) adv true k))
      Within (fun k r => 2 * εLWE k r + hidingError 1 (2 * k + 2) 1) :=
  gswINDCPA_indistinguishableWithin_of_reduction_le
    (fun _ => 1) (fun j => 2 * j + 2) (fun _ => 1) (fun _ => 1) Within εLWE hLWE

example
    (budget : ℕ → ℕ)
    (Within : ℕ → ℕ → Encryption.Adversary → Prop)
    (εLWE : ℕ → ℕ → ℝ≥0)
    (hLWE : ∀ k r adv, Within k r adv →
      Game.advantage
        (distinguishingGame
          (LWE.realEnsemble Parameters.dimension DepthParameters.samples DepthParameters.width
            (fun j => LWE.noiseLaw (DepthParameters.width j) (Parameters.noise j)) k)
          (lweDistinguisher Parameters.dimension DepthParameters.samples DepthParameters.width
            (Leveled.leveledAdversary DepthParameters.scheme (fun j => 2 * budget j)
              DepthParameters.secretWidth adv) k))
        (distinguishingGame
          (LWE.uniformEnsemble Parameters.dimension DepthParameters.samples DepthParameters.width k)
          (lweDistinguisher Parameters.dimension DepthParameters.samples DepthParameters.width
            (Leveled.leveledAdversary DepthParameters.scheme (fun j => 2 * budget j)
              DepthParameters.secretWidth adv) k)) ≤ εLWE k r) :
    Game.IndistinguishableWithin
      (fun adv k => ProbComp.eval (Encryption.game
        (Leveled.scheme DepthParameters.decryptionCircuits budget).keyGen
        (Leveled.scheme DepthParameters.decryptionCircuits budget).encrypt adv false k))
      (fun adv k => ProbComp.eval (Encryption.game
        (Leveled.scheme DepthParameters.decryptionCircuits budget).keyGen
        (Leveled.scheme DepthParameters.decryptionCircuits budget).encrypt adv true k))
      Within (fun k r => 4 * (dyadicSize (2 * budget k) : ℝ≥0) *
        dyadicSize (DepthParameters.secretWidth k) *
        (2 * εLWE k r + hidingError (Parameters.dimension k)
          (DepthParameters.samples k) (DepthParameters.width k))) :=
  gswLeveledINDCPA_indistinguishableWithin_of_reduction_le budget Within εLWE hLWE

/-! ### 3. Leveled FHE concrete finite transfers, selector comparison, and refutation -/

example :
    (2 * (2 * 2) + 1 : ℕ) / ProbComp.intervalSuccess (2 * (2 * 2) + 1) 3 <
      (3 : ℝ≥0) * 2 * 2 :=
  flatLeveled_loss_lt 2 2 3 (by decide) (by decide)

example
    {E : Homomorphic.Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (budget capacity width : ℕ → ℕ)
    (Within : ℕ → ℕ → Encryption.Adversary → Prop)
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hcapacity : ∀ n, width n ≤ capacity n)
    (εBase : ℕ → ℕ → ℝ≥0)
    (hBase : ∀ n r adv, Within n r adv →
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (flatLeveledAdversary E (fun _ => 3) (fun k => 2 * budget k) capacity adv)) n ≤
        εBase n r) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval
        (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt adv false n))
      (fun adv n => ProbComp.eval
        (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt adv true n))
      Within (fun n r => (8 / 7 : ℝ≥0) * (2 * (2 * budget n * capacity n) + 1 : ℕ) * εBase n r) :=
  flatLeveledFHE_indistinguishableWithin_of_reduction_le D (fun _ => 3) budget capacity width
    Within hwidth hcapacity (fun _ => le_rfl) εBase hBase

example
    {E : Homomorphic.Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (budget capacity width : ℕ → ℕ)
    (Within : ℕ → ℕ → Encryption.Adversary → Prop)
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hcapacity : ∀ n, width n ≤ capacity n)
    (εBase : ℕ → ℕ → ℝ≥0)
    (hBase : ∀ n r adv, Within n r adv →
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (leveledAdversary E (fun k => 2 * budget k) capacity adv)) n ≤ εBase n r) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval
        (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt adv false n))
      (fun adv n => ProbComp.eval
        (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt adv true n))
      Within (fun n r => 16 * (2 * budget n + 1 : ℝ≥0) * (capacity n + 1) * εBase n r) :=
  leveledFHE_mul_indistinguishableWithin_of_reduction_le D budget capacity width Within hwidth
    hcapacity εBase hBase

private def plaintextLeakEncrypt (_ : ℕ) (_ : List Bool) (m : Bool) : ProbComp (List Bool) :=
  pure [m]

private def plaintextLeakAdv : Encryption.Adversary where
  choose _ _ := pure ((false, true), [])
  guess _ _ c := pure (c.headD false)

example :
    ¬ Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval
        (Encryption.game (fun _ => pure ([], [])) plaintextLeakEncrypt adv false n))
      (fun adv n => ProbComp.eval
        (Encryption.game (fun _ => pure ([], [])) plaintextLeakEncrypt adv true n))
      (fun (_ : ℕ) (_ : Unit) (_ : Encryption.Adversary) => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro h
  have hle := h 0 () plaintextLeakAdv trivial
  have hadv : Game.advantage
      (ProbComp.eval (Encryption.game (fun _ => pure ([], [])) plaintextLeakEncrypt
        plaintextLeakAdv false 0))
      (ProbComp.eval (Encryption.game (fun _ => pure ([], [])) plaintextLeakEncrypt
        plaintextLeakAdv true 0)) = 1 := by
    simp [Game.advantage, Encryption.game, Encryption.gameOn,
      plaintextLeakEncrypt, plaintextLeakAdv, Game.succProbability]
  rw [hadv] at hle
  exact absurd hle (by norm_num)

end CslibFrontierTests.Crypto.ConcreteHomomorphic
