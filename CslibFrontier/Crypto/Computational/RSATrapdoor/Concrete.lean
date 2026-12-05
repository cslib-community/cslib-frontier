/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Factoring.Concrete
public import CslibFrontier.Crypto.Computational.RSAAttacks
public import CslibFrontier.Crypto.Computational.RSAHash
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Crypto.Computational.RSAUnitInversion.Converse
public import CslibFrontier.Crypto.Computational.TrapdoorFunction.RSA
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen

/-!
# Concrete conditional `(t, ε)` steps for RSA, unit-RSA, RSA-Hash, key recovery, and factoring

This module lifts the certified reductions across
`CslibFrontier/Crypto/Computational/RSATrapdoor.lean`,
`CslibFrontier/Crypto/Computational/RSAUnitInversion.lean`,
`CslibFrontier/Crypto/Computational/RSAUnitInversion/Converse.lean`,
`CslibFrontier/Crypto/Computational/RSAHash.lean`,
`CslibFrontier/Crypto/Computational/RSAAttacks.lean`, and
`CslibFrontier/Crypto/Computational/TrapdoorFunction/RSA.lean` into conditional `Game.SuccWithin`
steps (`Game.SuccWithin.of_reduction`), reusing
`Cslib.Crypto.FactoringConcrete.WithinFactoringTimeUpTo`
(`CslibFrontier/Crypto/Computational/Factoring/Concrete.lean`).

Resource model and source conventions:
* **No asymptotic recovery from halting steps alone (`#5285`):** `Game.WithinTimeOnUpTo` and
  `FactoringConcrete.WithinFactoringTimeUpTo` bound halting transitions of a finite-control machine
  without bounding its installed control-table size. Concrete reduction transfers below are
  therefore conditional reduction steps (`…_of_reduction_le`) that preserve whatever resource
  predicate callers enforce; uniform strict-PPT theorems remain
  `RSAOneWay.rsaUnitOneWay`, `RSAUnitOneWay.rsaOneWay`, `RSAOneWay.collisionResistantForOn_rsaHash`,
  `RSAOneWay.rsaKeyRecoveryHard`, `RSAKeyRecoveryHard.totientHard`, and
  `totientHard_iff_modulusFactoringHard`.
* **Boneh–Shoup Theorems 10.5 and 10.7, Exercise 10.26, and Katz–Lindell Theorem 9.50 /
  Corollary 9.51:** Boneh–Shoup Theorems 10.5 and 10.7 fix sampled RSA key parameters and derive
  executable wrappers; `succWithin_rsaInversion_of_unit_nonUnitFrac` and
  `succWithin_rsaInversion_of_unit_size` lift the same-adversary statistical comparison of Exercise
  10.26 (`4 / 2 ^ (ℓ n)`); and the conditional hierarchy covers `RSA → KeyRecovery → Totient ↔
  Factoring` without supplying the additional factoring-from-private-exponent implementation of
  Katz–Lindell Theorem 9.50 / Corollary 9.51.

## Main definitions

* `Cslib.Crypto.RSAConcrete.encRSAKeyInput`, `Cslib.Crypto.RSAConcrete.encRSAHashKeyInput`,
  `Cslib.Crypto.RSAConcrete.encBitPair`: named encodings for RSA public-key, RSA-Hash key, and
  collision pair inputs/outputs.
* `Cslib.Crypto.RSAConcrete.WithinRSATimeUpTo`,
  `Cslib.Crypto.RSAConcrete.WithinRSAHashCollisionTimeUpTo`,
  `Cslib.Crypto.RSAConcrete.WithinRSAKeyRecoveryTimeUpTo`,
  `Cslib.Crypto.RSAConcrete.WithinRSATotientTimeUpTo`: scalar halting-step predicates built on
  `Game.WithinTimeOnUpTo` (`CslibFrontier/Crypto/Game/Concrete.lean`).
* `Cslib.Crypto.RSAConcrete.rsaInputLenBound`: non-degenerate upper bound on
  `(encRSAInput x).length`.
* `Cslib.Crypto.RSAConcrete.trapdoorRSAInverter`: fixed-key non-vacuity RSA inverter.

## Main results

* `Cslib.Crypto.RSAConcrete.length_encRSAInput_le`,
  `Cslib.Crypto.RSAConcrete.length_encRSAHashKeyInput_le`: encoded challenge and hash-key bounds.
* `Cslib.Crypto.RSAConcrete.succWithin_rsaUnitInversion_of_reduction_le`,
  `Cslib.Crypto.RSAConcrete.succWithin_rsaInversion_of_unit_nonUnitFrac`,
  `Cslib.Crypto.RSAConcrete.succWithin_rsaInversion_of_unit_size`: concrete RSA ↔ Unit-RSA bounds.
* `Cslib.Crypto.RSAConcrete.succWithin_rsaHash_of_unitRSA_of_reduction_le`,
  `Cslib.Crypto.RSAConcrete.succWithin_rsaHash_of_rsa_of_reduction_le`: concrete RSA-Hash
  collision steps.
* `Cslib.Crypto.RSAConcrete.succWithin_rsaKeyRecovery_of_rsa_of_reduction_le`,
  `Cslib.Crypto.RSAConcrete.succWithin_totient_of_rsaKeyRecovery_of_reduction_le`,
  `Cslib.Crypto.RSAConcrete.succWithin_totient_of_modulusFactoring_of_reduction_le`,
  `Cslib.Crypto.RSAConcrete.succWithin_modulusFactoring_of_totient_of_reduction_le`,
  `Cslib.Crypto.RSAConcrete.succWithin_modulusFactoring_of_rsa_of_reduction_le`,
  `Cslib.Crypto.RSAConcrete.succWithin_rsaTrapdoor_iff_rsaInversion`: concrete RSA hierarchy and
  trapdoor game equivalence.
* `Cslib.Crypto.RSAConcrete.isPPT_trapdoorRSAInverter`,
  `Cslib.Crypto.RSAConcrete.succProbability_rsaInversionGame_trapdoorRSAInverter`,
  `Cslib.Crypto.RSAConcrete.not_rsaOneWay_pure`: uniform strict-PPT refutation on fixed keys.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.3 (pp. 403–405), Section 10.6.2 (Theorems 10.5 and 10.7, pp. 415–417), and Section
  10.11 (Exercises 10.25–10.26, p. 431).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 9.2.5 (Theorem 9.49, Theorem 9.50, Corollary 9.51).
-/

public section

namespace Cslib.Crypto.RSAConcrete

open Probability Turing.MultiTapeTM Cslib.Crypto.FactoringConcrete
open scoped NNReal

/-! ### Named encodings, resource predicates, and encoded input bounds -/

/-- Named encoding for an RSA public-key input `(1^n, pk)`. -/
abbrev encRSAKeyInput : (ℕ × RSAPublicKey) ↪ List Bool :=
  encProd encUnary encRSAPublicKey

/-- Named encoding for an RSA-Hash collision finder input `(1^n, k)`. -/
abbrev encRSAHashKeyInput : (ℕ × RSAHashKey) ↪ List Bool :=
  encProd encUnary encRSAHashKey

/-- Named encoding for a colliding bitstring pair `(m₁, m₂)`. -/
abbrev encBitPair : (List Bool × List Bool) ↪ List Bool :=
  encProd encBits encBits

/-- Scalar halting-step predicate on an `RSAInverter` up to encoded input bit length `maxLen n`.
Bounds transitions only, without bounding finite-control code size (`#5285`). -/
abbrev WithinRSATimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ) (inverter : RSAInverter) : Prop :=
  Game.WithinTimeOnUpTo encRSAInput encNat maxLen n t
    (fun x => Fin.val <$> inverter x.secParam x.publicKey x.challenge)

/-- Scalar halting-step predicate on an RSA-Hash `CollisionFinderFor RSAHashKey` up to encoded
input length `maxLen n`. Bounds transitions only (`#5285`). -/
abbrev WithinRSAHashCollisionTimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ)
    (A : CollisionFinderFor RSAHashKey) : Prop :=
  Game.WithinTimeOnUpTo encRSAHashKeyInput encBitPair maxLen n t (fun p => A p.1 p.2)

/-- Scalar halting-step predicate on an RSA private-exponent recovery adversary up to encoded
input length `maxLen n`. Bounds transitions only (`#5285`). -/
abbrev WithinRSAKeyRecoveryTimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ)
    (K : ℕ → RSAPublicKey → ProbComp ℕ) : Prop :=
  Game.WithinTimeOnUpTo encRSAKeyInput encNat maxLen n t (fun input => K input.1 input.2)

/-- Scalar halting-step predicate on an Euler totient adversary up to encoded input length
`maxLen n`. Bounds transitions only (`#5285`). -/
abbrev WithinRSATotientTimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ)
    (T : ℕ → ℕ → ProbComp ℕ) : Prop :=
  Game.WithinTimeOnUpTo encFactoringInput encNat maxLen n t (fun input => T input.1 input.2)

/-- Explicit non-zero upper bound on `(encRSAInput x).length` and
`(encRSAHashKeyInput (n, k)).length` given modulus bit-length bound `modBits n` and public-exponent
bit-length bound `expBits n`. -/
@[expose] def rsaInputLenBound (modBits expBits : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * n + 5 * modBits n + 2 * expBits n + 4

/-- Every `x : RSAInput` with `x.secParam = n`, `x.publicKey.N.size ≤ modBits n`, and
`x.publicKey.e.size ≤ expBits n` has encoded input length at most
`rsaInputLenBound modBits expBits n`. -/
theorem length_encRSAInput_le (modBits expBits : ℕ → ℕ) {n : ℕ} (x : RSAInput)
    (hn : x.secParam = n) (hN : x.publicKey.N.size ≤ modBits n)
    (he : x.publicKey.e.size ≤ expBits n) :
    (encRSAInput x).length ≤ rsaInputLenBound modBits expBits n := by
  unfold rsaInputLenBound
  have hlenN : (encNat x.publicKey.N).length ≤ modBits n := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using hN
  have hlene : (encNat x.publicKey.e).length ≤ expBits n := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using he
  have hch_size : (x.challenge : ℕ).size ≤ modBits n :=
    (Nat.size_le.mpr (x.challenge.isLt.trans (Nat.lt_size_self x.publicKey.N))).trans hN
  have hlenCh : (encNat (x.challenge : ℕ)).length ≤ modBits n := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using hch_size
  simp only [encRSAInput_apply, encRSAPublicKey_apply, RSAPublicKey.encResidue_apply,
    length_encProd, encUnary_apply, List.length_replicate, encBits_apply, hn]
  omega

/-- Every RSA-Hash input `(n, k)` with `k.publicKey.N.size ≤ modBits n`,
`k.publicKey.e.size ≤ expBits n`, and `k.base.size ≤ modBits n` has encoded length at most
`rsaInputLenBound modBits expBits n`. -/
theorem length_encRSAHashKeyInput_le (modBits expBits : ℕ → ℕ) {n : ℕ} {k : RSAHashKey}
    (hN : k.publicKey.N.size ≤ modBits n) (he : k.publicKey.e.size ≤ expBits n)
    (hy : k.base.size ≤ modBits n) :
    (encRSAHashKeyInput (n, k)).length ≤ rsaInputLenBound modBits expBits n := by
  unfold rsaInputLenBound
  have hlenN : (encNat k.publicKey.N).length ≤ modBits n := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using hN
  have hlene : (encNat k.publicKey.e).length ≤ expBits n := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using he
  have hleny : (encNat k.base).length ≤ modBits n := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using hy
  simp only [encRSAHashKeyInput, encRSAHashKey_apply, encRSAPublicKey_apply, length_encProd,
    encUnary_apply, List.length_replicate]
  omega

/-! ### Conditional RSA ↔ Unit-RSA steps (Theorem 10.5 and Exercises 10.25–10.26) -/

/-- **Conditional Theorem 10.5 (`RSA → Unit-RSA`):** given `rsaInversionGame` security under
`WithinRSA`, any target predicate `WithinTarget` certifying
`WithinRSA n (rRSA n r) (unitRSAToRSA A)` yields unit-RSA security with bound
`ε_rsa n (rRSA n r)`. -/
theorem succWithin_rsaUnitInversion_of_reduction_le
    {Res ResRSA : Type*} (gen : RSAGen)
    (WithinRSA : ℕ → ResRSA → RSAInverter → Prop)
    {ε_rsa : ℕ → ResRSA → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) WithinRSA ε_rsa)
    (rRSA : ℕ → Res → ResRSA)
    (WithinTarget : ℕ → Res → RSAInverter → Prop)
    (hred : ∀ n r A, WithinTarget n r A → WithinRSA n (rRSA n r) (unitRSAToRSA A)) :
    Game.SuccWithin (rsaUnitInversionGame gen) WithinTarget
      (fun n r => ε_rsa n (rRSA n r)) := by
  simpa only [one_mul, add_zero] using Game.SuccWithin.of_reduction hrsa unitRSAToRSA rRSA
    (fun _ _ => 1) (fun _ _ => 0) hred
    (fun n _ A _ => by
      simpa only [one_mul, add_zero] using succProbability_rsaUnitInversionGame_le gen A n)

/-- **Concrete converse from Unit-RSA to full RSA (non-unit fraction):** running the same inverter
`A` in both games, concrete unit-RSA security with bound `ε_unit` implies concrete full-RSA
security with additive loss `δ n` whenever every key in `(gen n).support` has non-unit fraction
`(N - φ(N)) / N ≤ δ n`. -/
theorem succWithin_rsaInversion_of_unit_nonUnitFrac {Res : Type*}
    (gen : RSAGen)
    {Within : ℕ → Res → RSAInverter → Prop}
    {ε_unit : ℕ → Res → ℝ≥0} {δ : ℕ → ℝ≥0}
    (hunit : Game.SuccWithin (rsaUnitInversionGame gen) Within ε_unit)
    (hδ : ∀ n, ∀ desc ∈ (gen n).support,
      ((desc.modulus - desc.modulus.totient : ℕ) : ℝ≥0) / desc.modulus ≤ δ n) :
    Game.SuccWithin (rsaInversionGame gen) Within (fun n r => ε_unit n r + δ n) := by
  intro n r A hw
  exact (succProbability_rsaInversionGame_le_of_nonUnitFrac_le gen A (hδ n)).trans
    (add_le_add (hunit n r A hw) le_rfl)

/-- **Concrete Exercise 10.26 (`Unit-RSA → RSA` with prime bit-length `ℓ n`):** running the same
inverter `A` in both games, when every key in `(gen n).support` has `ℓ n ≤ desc.p.size` and
`ℓ n ≤ desc.q.size`, concrete unit-RSA security with bound `ε_unit` implies concrete full-RSA
security with additive loss `4 / 2 ^ (ℓ n)`. -/
theorem succWithin_rsaInversion_of_unit_size {Res : Type*}
    (gen : RSAGen) (ℓ : ℕ → ℕ)
    {Within : ℕ → Res → RSAInverter → Prop}
    {ε_unit : ℕ → Res → ℝ≥0}
    (hunit : Game.SuccWithin (rsaUnitInversionGame gen) Within ε_unit)
    (hsize : ∀ n, ∀ desc ∈ (gen n).support, ℓ n ≤ desc.p.size ∧ ℓ n ≤ desc.q.size) :
    Game.SuccWithin (rsaInversionGame gen) Within
      (fun n r => ε_unit n r + 4 / (2 : ℝ≥0) ^ (ℓ n)) := by
  intro n r A hw
  exact (succProbability_rsaInversionGame_le_of_size gen A (hsize n)).trans
    (add_le_add (hunit n r A hw) le_rfl)

/-! ### Conditional RSA-Hash collision resistance (Theorem 10.7) -/

/-- **Conditional Theorem 10.7 (from unit-RSA):** when `desc.e` is prime on `(gen n).support`,
any target predicate `WithinTarget` certifying `WithinUnit n (rUnit n r) (rsaHashToRSA A)` bounds
the collision probability of `A` against `rsaHash` by `ε_unit n (rUnit n r)`. -/
theorem succWithin_rsaHash_of_unitRSA_of_reduction_le
    {Res ResUnit : Type*} (gen : RSAGen)
    (WithinUnit : ℕ → ResUnit → RSAInverter → Prop)
    {ε_unit : ℕ → ResUnit → ℝ≥0}
    (hunit : Game.SuccWithin (rsaUnitInversionGame gen) WithinUnit ε_unit)
    (hprime : ∀ n, ∀ desc ∈ (gen n).support, desc.e.Prime)
    (rUnit : ℕ → Res → ResUnit)
    (WithinTarget : ℕ → Res → CollisionFinderFor RSAHashKey → Prop)
    (hred : ∀ n r A, WithinTarget n r A → WithinUnit n (rUnit n r) (rsaHashToRSA A)) :
    Game.SuccWithin
      (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
        (rsaHashSetup gen) rsaHash validRSAHashInput)
      WithinTarget (fun n r => ε_unit n (rUnit n r)) := by
  simpa only [one_mul, add_zero] using Game.SuccWithin.of_reduction hunit rsaHashToRSA rUnit
    (fun _ _ => 1) (fun _ _ => 0) hred
    (fun n _ A _ => by
      simpa only [one_mul, add_zero] using
        succProbability_collisionGameFor_rsaHash_le_rsaUnitInversionGame gen A n (hprime n))

/-- **Conditional Theorem 10.7 (from full RSA):** when `desc.e` is prime on `(gen n).support`,
any target predicate `WithinTarget` certifying
`WithinRSA n (rRSA n r) (unitRSAToRSA (rsaHashToRSA A))` bounds the collision probability of `A`
against `rsaHash` by `ε_rsa n (rRSA n r)`. -/
theorem succWithin_rsaHash_of_rsa_of_reduction_le
    {Res ResRSA : Type*} (gen : RSAGen)
    (WithinRSA : ℕ → ResRSA → RSAInverter → Prop)
    {ε_rsa : ℕ → ResRSA → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) WithinRSA ε_rsa)
    (hprime : ∀ n, ∀ desc ∈ (gen n).support, desc.e.Prime)
    (rRSA : ℕ → Res → ResRSA)
    (WithinTarget : ℕ → Res → CollisionFinderFor RSAHashKey → Prop)
    (hred : ∀ n r A, WithinTarget n r A →
      WithinRSA n (rRSA n r) (unitRSAToRSA (rsaHashToRSA A))) :
    Game.SuccWithin
      (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
        (rsaHashSetup gen) rsaHash validRSAHashInput)
      WithinTarget (fun n r => ε_rsa n (rRSA n r)) := by
  simpa only [one_mul, add_zero] using
    Game.SuccWithin.of_reduction hrsa (fun A => unitRSAToRSA (rsaHashToRSA A)) rRSA
      (fun _ _ => 1) (fun _ _ => 0) hred
      (fun n _ A _ => by
        simpa only [one_mul, add_zero] using
          succProbability_collisionGameFor_rsaHash_le_rsaInversionGame gen A n (hprime n))

/-! ### Conditional RSA-to-factoring hierarchy and trapdoor equivalence -/

/-- **Conditional `RSA → KeyRecovery`:** transfers full-domain RSA inversion security along
`keyRecoveryToRSA` with factor `1`. -/
theorem succWithin_rsaKeyRecovery_of_rsa_of_reduction_le
    {Res ResRSA : Type*} (gen : RSAGen)
    (WithinRSA : ℕ → ResRSA → RSAInverter → Prop)
    {ε_rsa : ℕ → ResRSA → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) WithinRSA ε_rsa)
    (rRSA : ℕ → Res → ResRSA)
    (WithinTarget : ℕ → Res → (ℕ → RSAPublicKey → ProbComp ℕ) → Prop)
    (hred : ∀ n r K, WithinTarget n r K → WithinRSA n (rRSA n r) (keyRecoveryToRSA K)) :
    Game.SuccWithin (rsaKeyRecoveryGame gen) WithinTarget
      (fun n r => ε_rsa n (rRSA n r)) := by
  simpa only [one_mul, add_zero] using Game.SuccWithin.of_reduction hrsa keyRecoveryToRSA rRSA
    (fun _ _ => 1) (fun _ _ => 0) hred
    (fun n _ K _ => by
      simpa only [one_mul, add_zero] using succProbability_rsaKeyRecoveryGame_le gen K n)

/-- **Conditional `KeyRecovery → Totient`:** transfers RSA private-exponent recovery security
along `totientToKeyRecovery` with factor `1`. -/
theorem succWithin_totient_of_rsaKeyRecovery_of_reduction_le
    {Res ResKey : Type*} (gen : RSAGen)
    (WithinKey : ℕ → ResKey → (ℕ → RSAPublicKey → ProbComp ℕ) → Prop)
    {ε_key : ℕ → ResKey → ℝ≥0}
    (hkey : Game.SuccWithin (rsaKeyRecoveryGame gen) WithinKey ε_key)
    (rKey : ℕ → Res → ResKey)
    (WithinTarget : ℕ → Res → (ℕ → ℕ → ProbComp ℕ) → Prop)
    (hred : ∀ n r T, WithinTarget n r T → WithinKey n (rKey n r) (totientToKeyRecovery T)) :
    Game.SuccWithin (totientGame gen) WithinTarget
      (fun n r => ε_key n (rKey n r)) := by
  simpa only [one_mul, add_zero] using Game.SuccWithin.of_reduction hkey totientToKeyRecovery rKey
    (fun _ _ => 1) (fun _ _ => 0) hred
    (fun n _ T _ => by
      simpa only [one_mul, add_zero] using
        succProbability_totientGame_le_rsaKeyRecoveryGame gen T n)

/-- **Conditional `Factoring → Totient`:** transfers modulus factoring security along
`totientToFactor` with factor `1`. -/
theorem succWithin_totient_of_modulusFactoring_of_reduction_le
    {Res ResFac : Type*} (gen : RSAGen)
    (WithinFac : ℕ → ResFac → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop)
    {ε_fac : ℕ → ResFac → ℝ≥0}
    (hfac : Game.SuccWithin
      (modulusFactoringGame (fun n => (gen n).map RSADesc.modulus)) WithinFac ε_fac)
    (rFac : ℕ → Res → ResFac)
    (WithinTarget : ℕ → Res → (ℕ → ℕ → ProbComp ℕ) → Prop)
    (hred : ∀ n r T, WithinTarget n r T → WithinFac n (rFac n r) (totientToFactor T)) :
    Game.SuccWithin (totientGame gen) WithinTarget
      (fun n r => ε_fac n (rFac n r)) := by
  simpa only [one_mul, add_zero] using Game.SuccWithin.of_reduction hfac totientToFactor rFac
    (fun _ _ => 1) (fun _ _ => 0) hred
    (fun n _ T _ => by
      simpa only [one_mul, add_zero] using succProbability_totientGame_le gen T n)

/-- **Conditional `Totient → Factoring`:** transfers Euler totient security along
`factorToTotient` with factor `1`. -/
theorem succWithin_modulusFactoring_of_totient_of_reduction_le
    {Res ResTot : Type*} (gen : RSAGen)
    (WithinTot : ℕ → ResTot → (ℕ → ℕ → ProbComp ℕ) → Prop)
    {ε_tot : ℕ → ResTot → ℝ≥0}
    (htot : Game.SuccWithin (totientGame gen) WithinTot ε_tot)
    (rTot : ℕ → Res → ResTot)
    (WithinTarget : ℕ → Res → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop)
    (hred : ∀ n r F, WithinTarget n r F → WithinTot n (rTot n r) (factorToTotient F)) :
    Game.SuccWithin (modulusFactoringGame (fun n => (gen n).map RSADesc.modulus)) WithinTarget
      (fun n r => ε_tot n (rTot n r)) := by
  simpa only [one_mul, add_zero] using Game.SuccWithin.of_reduction htot factorToTotient rTot
    (fun _ _ => 1) (fun _ _ => 0) hred (fun n _ F _ => by
      rw [← totientGame_factorToTotient gen F n]
      simp)

/-- **Conditional `RSA → Factoring`:** transfers full-domain RSA inversion security along
`factorToRSA` with factor `1`. -/
theorem succWithin_modulusFactoring_of_rsa_of_reduction_le
    {Res ResRSA : Type*} (gen : RSAGen)
    (WithinRSA : ℕ → ResRSA → RSAInverter → Prop)
    {ε_rsa : ℕ → ResRSA → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) WithinRSA ε_rsa)
    (rRSA : ℕ → Res → ResRSA)
    (WithinTarget : ℕ → Res → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop)
    (hred : ∀ n r F, WithinTarget n r F → WithinRSA n (rRSA n r) (factorToRSA F)) :
    Game.SuccWithin (modulusFactoringGame (fun n => (gen n).map RSADesc.modulus)) WithinTarget
      (fun n r => ε_rsa n (rRSA n r)) := by
  simpa only [one_mul, add_zero] using Game.SuccWithin.of_reduction hrsa factorToRSA rRSA
    (fun _ _ => 1) (fun _ _ => 0) hred
    (fun n _ F _ => by
      simpa only [one_mul, add_zero] using
        succProbability_modulusFactoringGame_le_rsaInversionGame gen F n)

/-- Concrete `Game.SuccWithin` equivalence between `rsaTrapdoor` one-wayness (`owGame`) and
`rsaInversionGame`. -/
theorem succWithin_rsaTrapdoor_iff_rsaInversion {Res : Type*}
    (gen : RSAGen) (Within : ℕ → Res → RSAInverter → Prop) (ε : ℕ → Res → ℝ≥0) :
    Game.SuccWithin (fun A n => (rsaTrapdoor (gen n)).owGame (A n)) Within ε ↔
      Game.SuccWithin (rsaInversionGame gen) Within ε := by
  have hgame (A : RSAInverter) (n : ℕ) :
      (rsaTrapdoor (gen n)).owGame (A n) = rsaInversionGame gen A n :=
    (rsaInversionGame_eq gen A n).symm
  simp only [Game.SuccWithin, hgame]

/-! ### Fixed-key non-vacuity RSA inverter -/

/-- Trivial non-vacuity inverter for a fixed `RSADesc`: raises `y` to `desc.d` modulo `pk.N`. -/
@[expose] def trapdoorRSAInverter (desc : RSADesc) : RSAInverter :=
  fun _ pk y => pure ⟨rsaInvert pk.N desc.d y, Nat.mod_lt _ y.pos⟩

/-- `trapdoorRSAInverter desc` is a uniform strict PPT `RSAInverter`. -/
theorem isPPT_trapdoorRSAInverter (desc : RSADesc) :
    (trapdoorRSAInverter desc).IsPPT := by
  unfold RSAInverter.IsPPT trapdoorRSAInverter
  have hinv : ComputableInPolyTime
      (fun x : RSAInput => rsaInvert x.publicKey.N desc.d x.challenge)
      encRSAInput encNat :=
    computableInPolyTime_rsaInvert (by fun_prop) (ComputableInPolyTime.const desc.d)
      (by fun_prop) (fun x => x.challenge.pos)
  exact hinv.isPPTOn.congr fun _ => by simp

/-- On the fixed-key generator `fun _ => PMF.pure desc`, `trapdoorRSAInverter desc` wins
`rsaInversionGame` with exact probability `1`. -/
theorem succProbability_rsaInversionGame_trapdoorRSAInverter (desc : RSADesc) (n : ℕ) :
    Game.succProbability
      (rsaInversionGame (fun _ => PMF.pure desc) (trapdoorRSAInverter desc) n) = 1 := by
  have hgame : rsaInversionGame (fun _ => PMF.pure desc) (trapdoorRSAInverter desc) n =
      PMF.pure true := by
    rw [rsaInversionGame_eq]
    simp only [trapdoorRSAInverter, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind, ProbComp.eval_pure]
    rw [← PMF.bind_const (PMF.uniformOfFintype (Fin desc.modulus)) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    have hx : (⟨rsaInvert desc.modulus desc.d (rsaEval desc.modulus desc.e x),
        Nat.mod_lt _ (desc.publicKey.eval x).pos⟩ : Fin desc.modulus) = x :=
      Fin.ext (rsaInvert_rsaEval desc x.isLt)
    simp [hx]
  rw [hgame]
  simp [Game.succProbability]

/-- Uniform strict-PPT non-vacuity: `RSAOneWay` fails on any point-mass key generator
`fun _ => PMF.pure desc`. -/
theorem not_rsaOneWay_pure (desc : RSADesc) :
    ¬ RSAOneWay (fun _ => PMF.pure desc) := by
  intro h
  have hneg := h (trapdoorRSAInverter desc) (isPPT_trapdoorRSAInverter desc)
  have h1 : ∀ n, (1 : ℝ≥0) ≤
      Game.succProbability
        (rsaInversionGame (fun _ => PMF.pure desc) (trapdoorRSAInverter desc) n) :=
    fun n => (succProbability_rsaInversionGame_trapdoorRSAInverter desc n).ge
  exact not_negligible_const one_ne_zero (negligible_of_le hneg h1)

end Cslib.Crypto.RSAConcrete
