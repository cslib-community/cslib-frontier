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
* Positive witness: `constAdaptiveScheme` with uniform strict-PPT stateful simulator
  `constAdaptiveSim` satisfies `Scheme.Prv1SecureUniversal` (and hence `Scheme.Prv1Secure`) and
  gains `Scheme.PrvSimSecureUniversal` via `Scheme.Prv1SecureUniversal.prvSimSecureUniversal`.
* Non-vacuity refutations: reusing `leakyPrvScheme` and `not_prvSimSecure_leakyPrvScheme` from
  `CslibFrontierTests.Crypto.GarblingFoundationsAsymptotic`, `leakyPrvScheme` fails both
  `Scheme.Prv1Secure` (`not_prv1Secure_leakyPrvScheme`) and `Scheme.Prv1SecureUniversal`
  (`not_prv1SecureUniversal_leakyPrvScheme`).
* Standalone `#guard_msgs (whitespace := lax) in #print axioms` guards confirming all public
  certificates and asymptotic steps use only `[propext, Classical.choice, Quot.sound]`.
-/

public section

namespace CslibFrontierTests.Crypto.GarblingAdaptiveAsymptotic

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.GarblingFoundationsAsymptotic
open scoped NNReal

/-! ## Positive instance: constant empty garbling -/

/-- A garbling scheme over `ℕ` whose garbled outputs are always empty and whose semantics is
constant `[false]`. -/
def constAdaptiveScheme : Scheme ℕ where
  inLen := id
  outLen _ := 1
  size := id
  ev _ _ := [false]
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [], []⟩
  encode _ _ := []
  evalGarbled _ _ := []
  decode _ Y := if Y == [] then some [false] else none

/-- Constant-output stateful `Prv1Simulator` returning empty garblings `(⟨[], []⟩, ())` and `[]`. -/
def constAdaptiveSim : ℕ → Prv1Simulator ℕ Unit := fun _ =>
  { garble := fun _ => pure (⟨[], []⟩, ())
    input := fun _ _ => pure [] }

/-- Uniform strict-PPT witness for `constAdaptiveSim`. -/
theorem isPPT_constAdaptiveSim : Prv1Simulator.IsPPT encUnary encUnit constAdaptiveSim where
  garble := by ppt [constAdaptiveSim]
  input := by ppt [constAdaptiveSim]

/-- For every adaptive adversary `A`, `constAdaptiveScheme` and `constAdaptiveSim` have identical
real and simulated `Prv1` distributions, hence advantage `0`. -/
theorem constAdaptive_advantage_zero {σ τ : Type} (k : ℕ) (A : Prv1Adversary ℕ σ τ) :
    prv1Advantage constAdaptiveScheme (SideInfo.circ constAdaptiveScheme) k
      (constAdaptiveSim k) A = 0 := by
  have hexp :
      ProbComp.eval (prv1Experiment constAdaptiveScheme (SideInfo.circ constAdaptiveScheme) k
        (constAdaptiveSim k) A false) =
      ProbComp.eval (prv1Experiment constAdaptiveScheme (SideInfo.circ constAdaptiveScheme) k
        (constAdaptiveSim k) A true) := by
    simp [prv1Experiment, constAdaptiveSim, Scheme.garble, Scheme.coins,
      constAdaptiveScheme]
  rw [prv1Advantage, Experiment.advantage, hexp, Game.advantage_self]

/-- Positive witness: `constAdaptiveScheme` satisfies `Scheme.Prv1SecureUniversal`. -/
theorem constAdaptiveScheme_prv1SecureUniversal :
    constAdaptiveScheme.Prv1SecureUniversal (SideInfo.circ constAdaptiveScheme)
      encUnary encUnary :=
  ⟨Unit, encUnit, constAdaptiveSim, isPPT_constAdaptiveSim, fun _ _ _ _ A _ =>
    negligible_of_le negligible_zero fun k => (constAdaptive_advantage_zero k (A k)).le⟩

/-- Positive consequence: `constAdaptiveScheme` gains `PrvSimSecureUniversal` via
`Scheme.Prv1SecureUniversal.prvSimSecureUniversal`. -/
theorem constAdaptiveScheme_prvSimSecureUniversal :
    constAdaptiveScheme.PrvSimSecureUniversal (SideInfo.circ constAdaptiveScheme)
      encUnary encUnary :=
  constAdaptiveScheme_prv1SecureUniversal.prvSimSecureUniversal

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

/-! ## Axiom hygiene -/

/--
info: 'Cslib.Crypto.Garbling.isPPT_prvSimToPrv1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Garbling.isPPT_prvSimToPrv1

/--
info: 'Cslib.Crypto.Garbling.isPPTOn_prv1SimulatorToPrv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Garbling.isPPTOn_prv1SimulatorToPrv

/--
info: 'Cslib.Crypto.Garbling.Scheme.Prv1SecureUniversal.prv1Secure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Garbling.Scheme.Prv1SecureUniversal.prv1Secure

/--
info: 'Cslib.Crypto.Garbling.Scheme.Prv1Secure.prvSimSecure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Garbling.Scheme.Prv1Secure.prvSimSecure

/--
info: 'Cslib.Crypto.Garbling.Scheme.Prv1SecureUniversal.prvSimSecureUniversal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.Garbling.Scheme.Prv1SecureUniversal.prvSimSecureUniversal

end CslibFrontierTests.Crypto.GarblingAdaptiveAsymptotic
