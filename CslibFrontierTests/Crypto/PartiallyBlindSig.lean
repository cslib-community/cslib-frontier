/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.PartiallyBlindSig
import Mathlib.Tactic.NormNum

/-!
# Tests for Abe–Okamoto Partially Blind Schnorr-OR Signatures

Executable `decide +kernel` checks plus exact `PMF` point-mass and two-session partial blindness
tests over `ZMod 7`, covering protocol execution, `DecidableEq`/`Decidable` instances, non-vacuous
negative boundary witnesses (mismatched info tag `z' ≠ z`, tampered response coordinate, `g = 0`
degeneracy), and parallel OR-branch extraction on both the `pk` and `z` branches (including the
reprogrammed oracle `toyHashAlt`). All fixtures are hoisted to `@[expose] def` in lowerCamelCase.
-/

public section

namespace CslibFrontierTests.Crypto.PartiallyBlindSig

open Cslib.Crypto.Protocols.PartiallyBlindSig Cslib.Probability
open scoped ENNReal

/-- Toy hash oracle over `ZMod q` depending nontrivially on `(a', b', z, m)`. -/
@[expose] def toyHash (q : ℕ) (a b z m : ZMod q) : ZMod q :=
  a + 2 * b + 3 * z + 5 * m + 1

/-- Alternate reprogrammed toy hash oracle differing by `+ 1` for forking-extraction tests. -/
@[expose] def toyHashAlt (q : ℕ) (a b z m : ZMod q) : ZMod q :=
  toyHash q a b z m + 1

/-- Sample signer coins over `ZMod q`. -/
@[expose] def sampleSignerCoins (q : ℕ) : SignerCoins q := ⟨3, 5, 2⟩

/-- Sample blinding coins over `ZMod q`. -/
@[expose] def sampleBlindingCoins (q : ℕ) : BlindingCoins q := ⟨4, 1, 6, 2⟩

/-- Alternate blinding coins over `ZMod 7` for `instDecidableEqBlindingCoins` negative check. -/
@[expose] def altBlindingCoins7 : BlindingCoins 7 := ⟨4, 1, 6, 3⟩

/-- Sample honest signature produced by running the four-move protocol over `ZMod q`. -/
@[expose] def honestSig (q : ℕ) (g sk z m : ZMod q) : Signature q :=
  unblind
    (signerRespond sk (sampleSignerCoins q)
      (blindChallenge (toyHash q) g (sk • g) z m (signerCommit g z (sampleSignerCoins q))
        (sampleBlindingCoins q)))
    (sampleBlindingCoins q)

/-- Tampered signature modifying `rho` by `+ 1` over `ZMod 7`. -/
@[expose] def tamperedSig7 : Signature 7 :=
  ⟨(honestSig 7 2 4 3 1).rho + 1, (honestSig 7 2 4 3 1).omega,
    (honestSig 7 2 4 3 1).sigma, (honestSig 7 2 4 3 1).delta⟩

/-- Second signature for a real-branch (`pk`) fork over `ZMod 7` with `g = 2, pk = 4 • 2, z = 3`. -/
@[expose] def forkRealSig7 : Signature 7 :=
  ⟨(honestSig 7 2 4 3 1).rho - 4, (honestSig 7 2 4 3 1).omega + 1,
    (honestSig 7 2 4 3 1).sigma, (honestSig 7 2 4 3 1).delta⟩

/-- Second signature for an info-branch (`z`) fork over `ZMod 7` with `g = 2, z = 5 • 2 = 3`. -/
@[expose] def forkInfoSig7 : Signature 7 :=
  ⟨(honestSig 7 2 4 3 1).rho, (honestSig 7 2 4 3 1).omega,
    (honestSig 7 2 4 3 1).sigma - 5, (honestSig 7 2 4 3 1).delta + 1⟩

/-- Second signer coins used for session `1` of the adaptive two-session blindness test. -/
@[expose] def altSignerCoins (q : ℕ) (e₀ : ZMod q) : SignerCoins q := ⟨e₀ + 2, 1, 4⟩

/-- Local primality witness for `7`. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Executable completeness, blinding-coin matching, `DecidableEq` / `Decidable` instance
coverage, negative boundaries (mismatched `z' ≠ z`, tampered `rho`, `g = 0` accepting arbitrary
`rho, sigma`), and concrete OR-branch discrete-log extraction over `ZMod 7`. -/
theorem protocol_and_boundaries_decide :
    verify (toyHash 7) 2 (4 • 2) 3 1 (honestSig 7 2 4 3 1) ∧
    ¬ verify (toyHash 7) 2 (4 • 2) 5 1 (honestSig 7 2 4 3 1) ∧
    ¬ verify (toyHash 7) 2 (4 • 2) 3 1 tamperedSig7 ∧
    honestSig 7 2 4 3 1 ≠ tamperedSig7 ∧
    sampleBlindingCoins 7 ≠ altBlindingCoins7 ∧
    blindCommit (2 : ZMod 7) ((4 : ZMod 7) • 2) 3
        (signerCommit 2 3 (sampleSignerCoins 7)) (sampleBlindingCoins 7) =
      reconCommit 2 ((4 : ZMod 7) • 2) 3 (honestSig 7 2 4 3 1) ∧
    verify (toyHash 7) 0 0 0 1 ⟨5, 4, 6, 2⟩ ∧
    verify (toyHash 7) 0 0 0 1 ⟨0, 4, 0, 2⟩ ∧
    reconCommit (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 (honestSig 7 2 4 3 1) =
      reconCommit 2 ((4 : ZMod 7) • 2) 3 forkRealSig7 ∧
    reconCommit (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 (honestSig 7 2 4 3 1) =
      reconCommit 2 ((4 : ZMod 7) • 2) 3 forkInfoSig7 ∧
    extractDlog (honestSig 7 2 4 3 1).rho (honestSig 7 2 4 3 1).omega
      forkRealSig7.rho forkRealSig7.omega = 4 ∧
    extractDlog (honestSig 7 2 4 3 1).sigma (honestSig 7 2 4 3 1).delta
      forkInfoSig7.sigma forkInfoSig7.delta = 5 := by
  decide +kernel

/-- Parallel OR-branch special soundness instantiations over `ZMod 7` covering the reprogrammed
oracle (`toyHashAlt`) on the real (`pk`) branch, the info (`z`) branch, and exact discrete-log
recovery. -/
theorem algebraic_and_fork_theorems :
    ((honestSig 7 2 4 3 1).omega ≠ forkRealSig7.omega ∧
        extractDlog (honestSig 7 2 4 3 1).rho (honestSig 7 2 4 3 1).omega
          forkRealSig7.rho forkRealSig7.omega • (2 : ZMod 7) = (4 : ZMod 7) • 2 ∨
      (honestSig 7 2 4 3 1).delta ≠ forkRealSig7.delta ∧
        extractDlog (honestSig 7 2 4 3 1).sigma (honestSig 7 2 4 3 1).delta
          forkRealSig7.sigma forkRealSig7.delta • (2 : ZMod 7) = 3) ∧
    ((honestSig 7 2 4 3 1).omega ≠ forkInfoSig7.omega ∧
        extractDlog (honestSig 7 2 4 3 1).rho (honestSig 7 2 4 3 1).omega
          forkInfoSig7.rho forkInfoSig7.omega • (2 : ZMod 7) = (4 : ZMod 7) • 2 ∨
      (honestSig 7 2 4 3 1).delta ≠ forkInfoSig7.delta ∧
        extractDlog (honestSig 7 2 4 3 1).sigma (honestSig 7 2 4 3 1).delta
          forkInfoSig7.sigma forkInfoSig7.delta • (2 : ZMod 7) = 3) ∧
    extractDlog (honestSig 7 2 4 3 1).rho (honestSig 7 2 4 3 1).omega
      forkRealSig7.rho forkRealSig7.omega = 4 := by
  have hv7 : verify (toyHash 7) 2 ((4 : ZMod 7) • 2) 3 1 (honestSig 7 2 4 3 1) :=
    verify_unblind (toyHash 7) 2 3 4 1 (sampleSignerCoins 7) (sampleBlindingCoins 7)
  have hrecReal : reconCommit (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 (honestSig 7 2 4 3 1) =
      reconCommit 2 ((4 : ZMod 7) • 2) 3 forkRealSig7 := by decide +kernel
  have hrecInfo : reconCommit (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 (honestSig 7 2 4 3 1) =
      reconCommit 2 ((4 : ZMod 7) • 2) 3 forkInfoSig7 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · exact extract_witness_of_verify_fork (H₁ := toyHash 7) (H₂ := toyHashAlt 7) (m₂ := 1)
      hv7 (by decide +kernel) hrecReal (by decide +kernel)
  · exact extract_witness_of_fork hrecInfo (by decide +kernel)
  · exact extractDlog_eq_of_smul_eq (by decide) (congrArg CommitPair.a hrecReal) (by decide +kernel)

/-- Exact single-session `PMF` point masses over `ZMod 7` (`2401⁻¹` on a valid signature and `0` on
a tampered signature) plus adaptive two-session partial blindness for `m₀ = 1, m₁ = 6` sharing info
tag `z = 3`. -/
theorem pmf_partial_blindness_tests :
    sessionDist (toyHash 7) (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 1
        (signerCommit 2 3 (sampleSignerCoins 7)) (signerRespond 4 (sampleSignerCoins 7))
        ⟨5, honestSig 7 2 4 3 1⟩ = (2401 : ℝ≥0∞)⁻¹ ∧
    sessionDist (toyHash 7) (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 1
        (signerCommit 2 3 (sampleSignerCoins 7)) (signerRespond 4 (sampleSignerCoins 7))
        ⟨5, tamperedSig7⟩ = 0 ∧
    twoSessionDist (toyHash 7) (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 1 6
        (signerCommit 2 3 (sampleSignerCoins 7)) (signerRespond 4 (sampleSignerCoins 7))
        (fun e₀ => signerCommit 2 3 (altSignerCoins 7 e₀))
        (fun e₀ => signerRespond 4 (altSignerCoins 7 e₀)) =
      twoSessionDistSwapped (toyHash 7) (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 1 6
        (signerCommit 2 3 (sampleSignerCoins 7)) (signerRespond 4 (sampleSignerCoins 7))
        (fun e₀ => signerCommit 2 3 (altSignerCoins 7 e₀))
        (fun e₀ => signerRespond 4 (altSignerCoins 7 e₀)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sessionDist_apply _ _ _ _ _ _ _ (viewValid_honest 2 3 4 (sampleSignerCoins 7))]
    have hv : verify (toyHash 7) (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 1 (honestSig 7 2 4 3 1) :=
      verify_unblind (toyHash 7) 2 3 4 1 (sampleSignerCoins 7) (sampleBlindingCoins 7)
    simp only [hv, ↓reduceIte]
    norm_num
  · rw [sessionDist_apply _ _ _ _ _ _ _ (viewValid_honest 2 3 4 (sampleSignerCoins 7))]
    have hnv : ¬ verify (toyHash 7) (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 1 tamperedSig7 := by
      decide +kernel
    simp only [hnv, ↓reduceIte]
  · exact twoSessionDist_eq_swapped (toyHash 7) (2 : ZMod 7) ((4 : ZMod 7) • 2) 3 1 6
      (signerCommit 2 3 (sampleSignerCoins 7)) (signerRespond 4 (sampleSignerCoins 7))
      (fun e₀ => signerCommit 2 3 (altSignerCoins 7 e₀))
      (fun e₀ => signerRespond 4 (altSignerCoins 7 e₀))
      (viewValid_honest 2 3 4 (sampleSignerCoins 7))
      (fun e₀ => viewValid_honest 2 3 4 (altSignerCoins 7 e₀))

end CslibFrontierTests.Crypto.PartiallyBlindSig
