/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Primitives.Garbling.AdaptiveAsymptotic
public import CslibFrontierTests.Crypto.GarblingFoundationsAsymptotic
import CslibFrontier.Tactic.PPT

/-!
# Tests for uniform strict-PPT adaptive `Prv1` garbling reductions

Exercises `CslibFrontier.Crypto.Primitives.Garbling.AdaptiveAsymptotic`:
* Positive witness: reusing `constFalseScheme` from
  `CslibFrontierTests.Crypto.GarblingFoundationsAsymptotic`, the uniform strict-PPT stateful
  simulator `constAdaptiveSim` witnesses `Scheme.Prv1SecureUniversal`
  (`constFalseScheme_prv1SecureUniversal`, and hence `Scheme.Prv1Secure`), matching the selective
  conclusion `constFalseScheme_prvSimSecureUniversal`.
* Non-vacuity refutations: reusing `leakyPrvScheme` and `not_prvSimSecure_leakyPrvScheme` from
  `CslibFrontierTests.Crypto.GarblingFoundationsAsymptotic`, `leakyPrvScheme` fails both
  `Scheme.Prv1Secure` (`not_prv1Secure_leakyPrvScheme`) and `Scheme.Prv1SecureUniversal`
  (`not_prv1SecureUniversal_leakyPrvScheme`).
-/

public section

namespace CslibFrontierTests.Crypto.GarblingAdaptiveAsymptotic

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.GarblingFoundationsAsymptotic

/-! ## Positive instance: `constFalseScheme` -/

/-- Constant-output stateful `Prv1Simulator` returning empty garblings `(⟨[], []⟩, ())` and `[]`. -/
def constAdaptiveSim : ℕ → Prv1Simulator ℕ Unit := fun _ =>
  { garble := fun _ => pure (⟨[], []⟩, ())
    input := fun _ _ => pure [] }

/-- Uniform strict-PPT witness for `constAdaptiveSim`. -/
theorem isPPT_constAdaptiveSim : Prv1Simulator.IsPPT encUnary encUnit constAdaptiveSim where
  garble := by ppt [constAdaptiveSim]
  input := by ppt [constAdaptiveSim]

/-- For every adaptive adversary `A`, `constFalseScheme` and `constAdaptiveSim` have identical
real and simulated `Prv1` distributions, hence advantage `0`. -/
theorem constAdaptive_advantage_zero {σ τ : Type} (k : ℕ) (A : Prv1Adversary ℕ σ τ) :
    prv1Advantage constFalseScheme (SideInfo.circ constFalseScheme) k
      (constAdaptiveSim k) A = 0 := by
  have hexp :
      ProbComp.eval (prv1Experiment constFalseScheme (SideInfo.circ constFalseScheme) k
        (constAdaptiveSim k) A false) =
      ProbComp.eval (prv1Experiment constFalseScheme (SideInfo.circ constFalseScheme) k
        (constAdaptiveSim k) A true) := by
    simp [prv1Experiment, constAdaptiveSim, Scheme.garble, Scheme.coins,
      constFalseScheme]
  rw [prv1Advantage, Experiment.advantage, hexp, Game.advantage_self]

/-- Positive witness: `constFalseScheme` satisfies `Scheme.Prv1SecureUniversal`. -/
theorem constFalseScheme_prv1SecureUniversal :
    constFalseScheme.Prv1SecureUniversal (SideInfo.circ constFalseScheme)
      encUnary encUnary :=
  ⟨Unit, encUnit, constAdaptiveSim, isPPT_constAdaptiveSim, fun _ _ _ _ A _ =>
    negligible_of_le negligible_zero fun k => (constAdaptive_advantage_zero k (A k)).le⟩

/-! ## Non-vacuity refutations via `leakyPrvScheme` -/

/-- Non-vacuity: `leakyPrvScheme` fails `Scheme.Prv1Secure`, via `not_prvSimSecure_leakyPrvScheme`
and `Scheme.Prv1Secure.prvSimSecure`. -/
theorem not_prv1Secure_leakyPrvScheme :
    ¬ leakyPrvScheme.Prv1Secure (SideInfo.circ leakyPrvScheme) encUnary encUnary :=
  fun h => not_prvSimSecure_leakyPrvScheme h.prvSimSecure

/-- Non-vacuity: `leakyPrvScheme` fails `Scheme.Prv1SecureUniversal`, via
`not_prv1Secure_leakyPrvScheme` and `Scheme.Prv1SecureUniversal.prv1Secure`. -/
theorem not_prv1SecureUniversal_leakyPrvScheme :
    ¬ leakyPrvScheme.Prv1SecureUniversal (SideInfo.circ leakyPrvScheme) encUnary encUnary :=
  fun h => not_prv1Secure_leakyPrvScheme h.prv1Secure

end CslibFrontierTests.Crypto.GarblingAdaptiveAsymptotic
