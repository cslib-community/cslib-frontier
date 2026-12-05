/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RSAAttacks
public import CslibFrontier.Crypto.Computational.RSAHash
public import CslibFrontier.Crypto.Computational.RSASignature
public import CslibFrontier.Crypto.Computational.RSASignatureAttacks
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Crypto.Computational.RSAUnitInversion.Converse
public import CslibFrontier.Crypto.Computational.TrapdoorFunction.RSA
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# Concrete `(t, q, ε)` security of RSA inversion, RSA-Hash, RSA trapdoor, and RSA signature attacks

This module lifts the certified RSA reductions across
`CslibFrontier.Crypto.Computational.RSATrapdoor`,
`CslibFrontier.Crypto.Computational.RSAUnitInversion`,
`CslibFrontier.Crypto.Computational.RSAUnitInversion.Converse`,
`CslibFrontier.Crypto.Computational.RSAHash`,
`CslibFrontier.Crypto.Computational.RSAAttacks`,
`CslibFrontier.Crypto.Computational.TrapdoorFunction.RSA`, and
`CslibFrontier.Crypto.Computational.RSASignatureAttacks` into the concrete resource-indexed
framework of `CslibFrontier.Crypto.Game.Concrete` (`Game.SuccWithin`).

Key features:
* **Non-degenerate length bounds:** RSA inverters, RSA-Hash collision finders, RSA key-recovery
  algorithms, totient algorithms, and factoring algorithms are parameterized either by full
  encoded-input length schedules (`WithinRSATime`, `WithinRSAHashCollisionTime`,
  `WithinRSAKeyRecoveryTime`, `WithinRSATotientTime`, `WithinRSAFactoringTime`) or by explicit
  caller-supplied scalar length bounds `maxLen : ℕ → ℕ` (`Within*TimeUpTo`), with explicit
  bit-length bound `rsaInputLenBound modBits expBits` on `encRSAInput`.
* **Concrete RSA ↔ Unit-RSA equivalence (Theorem 10.5 and Exercises 10.25–10.26):**
  `succWithin_rsaUnitInversion_of_rsa` lifts `unitRSAToRSA` with factor `1`, while
  `succWithin_rsaInversion_of_unit_nonUnitFrac` and `succWithin_rsaInversion_of_unit_size` lift the
  converse with the exact statistical distance loss `4 / 2 ^ (ℓ n)` when both prime factors have at
  least `ℓ n` bits.
* **Concrete RSA-Hash collision resistance (Theorem 10.7):** `succWithin_rsaHash_of_unitRSA`,
  `succWithin_rsaHash_of_rsa`, and `succProbability_rsaHash_le_of_rsaWithinTimeUpTo` bound
  `collisionGameFor (rsaHashSetup gen) rsaHash validRSAHashInput` with factor `1` on prime
  exponents via `rsaHashToRSA` and `unitRSAToRSA`.
* **Concrete RSA-to-factoring hierarchy (`RSAOneWay ⇒ RSAKeyRecoveryHard ⇒ TotientHard ⇔
  ModulusFactoringHard`):** `succWithin_rsaKeyRecovery_of_rsa`,
  `succWithin_totient_of_rsaKeyRecovery`, `succWithin_totient_of_modulusFactoring`,
  `succWithin_modulusFactoring_of_totient`, and `succWithin_modulusFactoring_of_rsa`.
* **Concrete RSA trapdoor equivalence & unhashed/multiplicative RSA signature attacks:**
  `succWithin_rsaTrapdoor_iff_rsaInversion` equates `rsaTrapdoor` `owGame` and `rsaInversionGame`;
  `succProbability_eufCma_unhashedRSAExistentialForger` (`1` in `0` signing queries),
  `succProbability_eufCma_unhashedRSAUniversalForger_sub_one` (`1` in `≤ 1` query),
  `succProbability_eufCma_unhashedRSAUniversalForger_uniform` (`1 - (φ(N))⁻¹` on units in `≤ 1`
  query), and `succProbability_eufCma_rsaMultiplicativeForger` (`1` in `≤ 2` queries) provide
  exact concrete attack bounds separating unhashed/multiplicative RSA signatures from full-domain
  hashed signatures.
* **Non-vacuity & asymptotic recovery:** `trapdoorRSAInverter desc` achieves success probability
  `1` on fixed-key `PMF.pure desc`, while `rsaOneWay_of_withinRSATime`,
  `rsaUnitOneWay_of_withinRSATime`, `collisionResistantForOn_rsaHash_of_withinRSATime`,
  `rsaKeyRecoveryHard_of_withinRSATime`, `totientHard_of_withinRSATime`,
  `modulusFactoringHard_of_withinRSATime`, and `rsaKeyExchange_anonKESecure_of_withinRSATime`
  recover the asymptotic theorems.

## Main definitions

* `Cslib.Crypto.RSAConcrete.encRSAKeyInput`, `Cslib.Crypto.RSAConcrete.encRSAHashKeyInput`,
  `Cslib.Crypto.RSAConcrete.encBitPair`, `Cslib.Crypto.RSAConcrete.encRSAFactorInput`,
  `Cslib.Crypto.RSAConcrete.encRSAFactorPair`: named encodings for RSA reduction inputs/outputs.
* `Cslib.Crypto.RSAConcrete.WithinRSATime`, `Cslib.Crypto.RSAConcrete.WithinRSATimeUpTo`,
  `Cslib.Crypto.RSAConcrete.WithinRSAHashCollisionTime`,
  `Cslib.Crypto.RSAConcrete.WithinRSAHashCollisionTimeUpTo`,
  `Cslib.Crypto.RSAConcrete.WithinRSAKeyRecoveryTime`,
  `Cslib.Crypto.RSAConcrete.WithinRSAKeyRecoveryTimeUpTo`,
  `Cslib.Crypto.RSAConcrete.WithinRSATotientTime`,
  `Cslib.Crypto.RSAConcrete.WithinRSATotientTimeUpTo`,
  `Cslib.Crypto.RSAConcrete.WithinRSAFactoringTime`,
  `Cslib.Crypto.RSAConcrete.WithinRSAFactoringTimeUpTo`: concrete halting-step predicates.
* `Cslib.Crypto.RSAConcrete.rsaInputLenBound`: non-degenerate upper bound on
  `(encRSAInput x).length`.
* `Cslib.Crypto.RSAConcrete.trapdoorRSAInverter`: fixed-key non-vacuity RSA inverter.

## Main results

* `Cslib.Crypto.RSAConcrete.length_encRSAInput_le`: verifies `rsaInputLenBound`.
* `Cslib.Crypto.RSAConcrete.exists_withinRSATime`,
  `Cslib.Crypto.RSAConcrete.exists_withinRSATime_unitRSAToRSA`,
  `Cslib.Crypto.RSAConcrete.exists_withinRSATimeUpTo_unitRSAToRSA`,
  `Cslib.Crypto.RSAConcrete.exists_withinRSATime_rsaHashToRSA`,
  `Cslib.Crypto.RSAConcrete.exists_withinRSATimeUpTo_rsaHashToRSA`,
  `Cslib.Crypto.RSAConcrete.exists_withinRSATimeUpTo_unitRSAToRSA_rsaHashToRSA`,
  `Cslib.Crypto.RSAConcrete.exists_withinRSATimeUpTo_keyRecoveryToRSA`,
  `Cslib.Crypto.RSAConcrete.exists_withinRSATimeUpTo_factorToRSA`: monotone polynomial halting
  step schedules.
* `Cslib.Crypto.RSAConcrete.succWithin_rsaUnitInversion_of_rsa`,
  `Cslib.Crypto.RSAConcrete.succWithin_rsaInversion_of_unit_nonUnitFrac`,
  `Cslib.Crypto.RSAConcrete.succWithin_rsaInversion_of_unit_size`: concrete RSA ↔ Unit-RSA bounds.
* `Cslib.Crypto.RSAConcrete.succWithin_rsaHash_of_unitRSA`,
  `Cslib.Crypto.RSAConcrete.succWithin_rsaHash_of_rsa`,
  `Cslib.Crypto.RSAConcrete.succProbability_rsaHash_le_of_rsaWithinTimeUpTo`: concrete RSA-Hash
  collision bounds.
* `Cslib.Crypto.RSAConcrete.succWithin_rsaKeyRecovery_of_rsa`,
  `Cslib.Crypto.RSAConcrete.succWithin_totient_of_rsaKeyRecovery`,
  `Cslib.Crypto.RSAConcrete.succWithin_totient_of_modulusFactoring`,
  `Cslib.Crypto.RSAConcrete.succWithin_modulusFactoring_of_totient`,
  `Cslib.Crypto.RSAConcrete.succWithin_modulusFactoring_of_rsa`,
  `Cslib.Crypto.RSAConcrete.succWithin_rsaTrapdoor_iff_rsaInversion`: concrete RSA hierarchy and
  trapdoor bounds.
* `Cslib.Crypto.RSAConcrete.succProbability_eufCma_unhashedRSAExistentialForger`,
  `Cslib.Crypto.RSAConcrete.succProbability_eufCma_unhashedRSAUniversalForger_sub_one`,
  `Cslib.Crypto.RSAConcrete.succProbability_eufCma_unhashedRSAUniversalForger_uniform`,
  `Cslib.Crypto.RSAConcrete.succProbability_eufCma_rsaMultiplicativeForger`,
  `Cslib.Crypto.RSAConcrete.not_succWithin_unhashedRSA_zeroQuery_lt_one`,
  `Cslib.Crypto.RSAConcrete.not_succWithin_rsa_pure_lt_one`: concrete attack and non-vacuity
  witnesses.
* `Cslib.Crypto.RSAConcrete.rsaOneWay_of_withinRSATime`,
  `Cslib.Crypto.RSAConcrete.rsaOneWay_of_withinRSATimeUpTo`,
  `Cslib.Crypto.RSAConcrete.rsaUnitOneWay_of_withinRSATime`,
  `Cslib.Crypto.RSAConcrete.collisionResistantForOn_rsaHash_of_withinRSATime`,
  `Cslib.Crypto.RSAConcrete.rsaKeyRecoveryHard_of_withinRSATime`,
  `Cslib.Crypto.RSAConcrete.totientHard_of_withinRSATime`,
  `Cslib.Crypto.RSAConcrete.modulusFactoringHard_of_withinRSATime`,
  `Cslib.Crypto.RSAConcrete.rsaKeyExchange_anonKESecure_of_withinRSATime`: asymptotic recovery.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.3 (pp. 403–405), Section 10.6.2 (Theorems 10.5 and 10.7, pp. 415–417), Section 10.11
  (Exercises 10.25–10.26, p. 431), Section 13.3 (pp. 536–537), and Section 13.6 (p. 547).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 9.2.4–9.2.5 (Definition 9.46, Theorems 9.49–9.50).
-/

public section

namespace Cslib.Crypto.RSAConcrete

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Named encodings and concrete resource predicates -/

/-- Named encoding for an RSA public-key input `(1^n, pk)`. -/
abbrev encRSAKeyInput : (ℕ × RSAPublicKey) ↪ List Bool :=
  encProd encUnary encRSAPublicKey

/-- Named encoding for an RSA-Hash collision finder input `(1^n, k)`. -/
abbrev encRSAHashKeyInput : (ℕ × RSAHashKey) ↪ List Bool :=
  encProd encUnary encRSAHashKey

/-- Named encoding for a colliding bitstring pair `(m₁, m₂)`. -/
abbrev encBitPair : (List Bool × List Bool) ↪ List Bool :=
  encProd encBits encBits

/-- Named encoding for a modulus input `(1^n, N)`. -/
abbrev encRSAFactorInput : (ℕ × ℕ) ↪ List Bool :=
  encProd encUnary encNat

/-- Named encoding for a factor pair `(a, b)` in binary. -/
abbrev encRSAFactorPair : (ℕ × ℕ) ↪ List Bool :=
  encProd encNat encNat

/-- Length-schedule halting step predicate on an `RSAInverter`: one uniform halting fair-coin
machine reads `encRSAInput` and outputs the returned residue in binary within
`T (encRSAInput x).length` steps. -/
@[expose] def WithinRSATime (_n : ℕ) (T : ℕ → ℕ) (inverter : RSAInverter) : Prop :=
  ComputesInTimeOn encRSAInput encNat (fun x => T (encRSAInput x).length)
    (fun x => Fin.val <$> inverter x.secParam x.publicKey x.challenge)

/-- Scalar halting step predicate on an `RSAInverter` up to encoded input bit length `maxLen n`
(non-degenerate, supplied by the caller). -/
@[expose] def WithinRSATimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ) (inverter : RSAInverter) : Prop :=
  ∃ T : ℕ → ℕ, (∀ m ≤ maxLen n, T m ≤ t) ∧ WithinRSATime n T inverter

/-- Length-schedule halting step predicate on an RSA-Hash `CollisionFinderFor RSAHashKey`. -/
@[expose] def WithinRSAHashCollisionTime (_n : ℕ) (T : ℕ → ℕ)
    (A : CollisionFinderFor RSAHashKey) : Prop :=
  ComputesInTimeOn encRSAHashKeyInput encBitPair
    (fun p => T (encRSAHashKeyInput p).length) (fun p => A p.1 p.2)

/-- Scalar halting step predicate on an RSA-Hash collision finder up to encoded input length
`maxLen n`. -/
@[expose] def WithinRSAHashCollisionTimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ)
    (A : CollisionFinderFor RSAHashKey) : Prop :=
  ∃ T : ℕ → ℕ, (∀ m ≤ maxLen n, T m ≤ t) ∧ WithinRSAHashCollisionTime n T A

/-- Length-schedule halting step predicate on an RSA private-exponent recovery adversary. -/
@[expose] def WithinRSAKeyRecoveryTime (_n : ℕ) (T : ℕ → ℕ)
    (K : ℕ → RSAPublicKey → ProbComp ℕ) : Prop :=
  ComputesInTimeOn encRSAKeyInput encNat
    (fun input => T (encRSAKeyInput input).length) (fun input => K input.1 input.2)

/-- Scalar halting step predicate on an RSA private-exponent recovery adversary up to encoded
input length `maxLen n`. -/
@[expose] def WithinRSAKeyRecoveryTimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ)
    (K : ℕ → RSAPublicKey → ProbComp ℕ) : Prop :=
  ∃ T : ℕ → ℕ, (∀ m ≤ maxLen n, T m ≤ t) ∧ WithinRSAKeyRecoveryTime n T K

/-- Length-schedule halting step predicate on an Euler totient adversary. -/
@[expose] def WithinRSATotientTime (_n : ℕ) (T : ℕ → ℕ)
    (T_adv : ℕ → ℕ → ProbComp ℕ) : Prop :=
  ComputesInTimeOn encRSAFactorInput encNat
    (fun input => T (encRSAFactorInput input).length) (fun input => T_adv input.1 input.2)

/-- Scalar halting step predicate on an Euler totient adversary up to encoded input length
`maxLen n`. -/
@[expose] def WithinRSATotientTimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ)
    (T_adv : ℕ → ℕ → ProbComp ℕ) : Prop :=
  ∃ T : ℕ → ℕ, (∀ m ≤ maxLen n, T m ≤ t) ∧ WithinRSATotientTime n T T_adv

/-- Length-schedule halting step predicate on a modulus factoring adversary. -/
@[expose] def WithinRSAFactoringTime (_n : ℕ) (T : ℕ → ℕ)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) : Prop :=
  ComputesInTimeOn encRSAFactorInput encRSAFactorPair
    (fun input => T (encRSAFactorInput input).length) (fun input => F input.1 input.2)

/-- Scalar halting step predicate on a modulus factoring adversary up to encoded input length
`maxLen n`. -/
@[expose] def WithinRSAFactoringTimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) : Prop :=
  ∃ T : ℕ → ℕ, (∀ m ≤ maxLen n, T m ≤ t) ∧ WithinRSAFactoringTime n T F

/-- Explicit non-zero upper bound on `(encRSAInput x).length` given modulus bit-length bound
`modBits n` and public-exponent bit-length bound `expBits n`. -/
@[expose] def rsaInputLenBound (modBits expBits : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * n + 5 * modBits n + 2 * expBits n + 4

/-- Every `x : RSAInput` with `x.secParam = n`, `x.publicKey.N.size ≤ modBits n`, and
`x.publicKey.e.size ≤ expBits n` has encoded input length at most
`rsaInputLenBound modBits expBits n`. -/
theorem length_encRSAInput_le (modBits expBits : ℕ → ℕ) {n : ℕ} (x : RSAInput)
    (hn : x.secParam = n)
    (hN : x.publicKey.N.size ≤ modBits n)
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

/-! ### Monotone polynomial halting step schedules -/

/-- Extract a monotone polynomial `WithinRSATime` schedule for any uniform strict PPT
`RSAInverter`. -/
theorem exists_withinRSATime {A : RSAInverter} (hA : A.IsPPT) :
    ∃ T : ℕ → ℕ, Monotone T ∧ PolynomiallyBounded T ∧ ∀ n, WithinRSATime n T A := by
  obtain ⟨t, ht, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA
  obtain ⟨c, d, hle⟩ := ht.exists_le
  exact ⟨fun m => c * (m + 1) ^ d,
    fun _ _ hm => Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d),
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d),
    fun _ => hcomp.mono hle⟩

/-- Extract a monotone polynomial scalar `WithinRSATimeUpTo maxLen` schedule for any uniform
strict PPT `RSAInverter`. -/
theorem exists_withinRSATimeUpTo (maxLen : ℕ → ℕ) {A : RSAInverter} (hA : A.IsPPT) :
    ∃ T : ℕ → ℕ, Monotone T ∧ PolynomiallyBounded T ∧
      ∀ n, WithinRSATimeUpTo maxLen n (T (maxLen n)) A := by
  obtain ⟨T, hmono, hpoly, hcomp⟩ := exists_withinRSATime hA
  exact ⟨T, hmono, hpoly, fun n => ⟨T, fun _ hm => hmono hm, hcomp n⟩⟩

/-- Extract a monotone polynomial halting step schedule for `unitRSAToRSA A`. -/
theorem exists_withinRSATime_unitRSAToRSA {A : RSAInverter} (hA : A.IsPPT) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinRSATime n T_red (unitRSAToRSA A) :=
  exists_withinRSATime (isPPT_unitRSAToRSA hA)

/-- Extract a monotone polynomial scalar `WithinRSATimeUpTo maxLen` schedule for
`unitRSAToRSA A`. -/
theorem exists_withinRSATimeUpTo_unitRSAToRSA (maxLen : ℕ → ℕ)
    {A : RSAInverter} (hA : A.IsPPT) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinRSATimeUpTo maxLen n (T_red (maxLen n)) (unitRSAToRSA A) :=
  exists_withinRSATimeUpTo maxLen (isPPT_unitRSAToRSA hA)

/-- Extract a monotone polynomial halting step schedule for `rsaHashToRSA A`. -/
theorem exists_withinRSATime_rsaHashToRSA {A : CollisionFinderFor RSAHashKey}
    (hA : IsPPTOn encRSAHashKeyInput encBitPair (fun p => A p.1 p.2)) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinRSATime n T_red (rsaHashToRSA A) :=
  exists_withinRSATime (isPPT_rsaHashToRSA hA)

/-- Extract a monotone polynomial scalar `WithinRSATimeUpTo maxLen` schedule for
`rsaHashToRSA A`. -/
theorem exists_withinRSATimeUpTo_rsaHashToRSA (maxLen : ℕ → ℕ)
    {A : CollisionFinderFor RSAHashKey}
    (hA : IsPPTOn encRSAHashKeyInput encBitPair (fun p => A p.1 p.2)) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinRSATimeUpTo maxLen n (T_red (maxLen n)) (rsaHashToRSA A) :=
  exists_withinRSATimeUpTo maxLen (isPPT_rsaHashToRSA hA)

/-- Extract a monotone polynomial scalar `WithinRSATimeUpTo maxLen` schedule for the composed
RSA-Hash-to-full-RSA reduction `unitRSAToRSA (rsaHashToRSA A)`. -/
theorem exists_withinRSATimeUpTo_unitRSAToRSA_rsaHashToRSA (maxLen : ℕ → ℕ)
    {A : CollisionFinderFor RSAHashKey}
    (hA : IsPPTOn encRSAHashKeyInput encBitPair (fun p => A p.1 p.2)) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinRSATimeUpTo maxLen n (T_red (maxLen n)) (unitRSAToRSA (rsaHashToRSA A)) :=
  exists_withinRSATimeUpTo maxLen (isPPT_unitRSAToRSA (isPPT_rsaHashToRSA hA))

/-- Extract a monotone polynomial scalar `WithinRSATimeUpTo maxLen` schedule for
`keyRecoveryToRSA K`. -/
theorem exists_withinRSATimeUpTo_keyRecoveryToRSA (maxLen : ℕ → ℕ)
    {K : ℕ → RSAPublicKey → ProbComp ℕ}
    (hK : IsPPTOn encRSAKeyInput encNat (fun input => K input.1 input.2)) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinRSATimeUpTo maxLen n (T_red (maxLen n)) (keyRecoveryToRSA K) :=
  exists_withinRSATimeUpTo maxLen (isPPT_keyRecoveryToRSA hK)

/-- Extract a monotone polynomial scalar `WithinRSATimeUpTo maxLen` schedule for
`factorToRSA F`. -/
theorem exists_withinRSATimeUpTo_factorToRSA (maxLen : ℕ → ℕ)
    {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn encRSAFactorInput encRSAFactorPair (fun input => F input.1 input.2)) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinRSATimeUpTo maxLen n (T_red (maxLen n)) (factorToRSA F) :=
  exists_withinRSATimeUpTo maxLen (isPPT_factorToRSA hF)

/-! ### Concrete RSA ↔ Unit-RSA equivalence (Theorem 10.5 and Exercises 10.25–10.26) -/

/-- **Concrete Theorem 10.5 (`RSA → Unit-RSA`):** concrete `WithinRSATimeUpTo maxLen` full-domain
RSA security transfers to unit-preimage RSA security with factor `1` and additive loss `0` via
`unitRSAToRSA` along any explicit reduction clock `redTime`. -/
theorem succWithin_rsaUnitInversion_of_rsa
    (gen : RSAGen) (maxLen : ℕ → ℕ) {ε_rsa : ℕ → ℕ → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) (WithinRSATimeUpTo maxLen) ε_rsa)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin (rsaUnitInversionGame gen)
      (fun n t A => WithinRSATimeUpTo maxLen n t A ∧
        WithinRSATimeUpTo maxLen n (redTime n t) (unitRSAToRSA A))
      (fun n t => ε_rsa n (redTime n t)) := by
  rintro n t A ⟨_, hred⟩
  exact (succProbability_rsaUnitInversionGame_le gen A n).trans
    (hrsa n (redTime n t) (unitRSAToRSA A) hred)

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

/-- **Concrete Exercise 10.26 (`Unit-RSA → RSA` with prime bit-length `ℓ n`):** when every key
in `(gen n).support` has prime factors with `ℓ n ≤ desc.p.size` and `ℓ n ≤ desc.q.size`, concrete
unit-RSA security with bound `ε_unit` implies concrete full-RSA security with explicit statistical
distance loss `4 / 2 ^ (ℓ n)`. -/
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

/-! ### Concrete RSA-Hash collision resistance (Theorem 10.7) -/

/-- **Concrete Theorem 10.7 (from unit-RSA):** when `desc.e` is prime on `(gen n).support`,
concrete `WithinRSATimeUpTo maxRSALen` unit-RSA security transfers to concrete collision resistance
of `rsaHash` with factor `1` and loss `0` via `rsaHashToRSA`. -/
theorem succWithin_rsaHash_of_unitRSA
    (gen : RSAGen) (maxRSALen maxHashLen : ℕ → ℕ) {ε_unit : ℕ → ℕ → ℝ≥0}
    (hunit : Game.SuccWithin (rsaUnitInversionGame gen) (WithinRSATimeUpTo maxRSALen) ε_unit)
    (hprime : ∀ n, ∀ desc ∈ (gen n).support, desc.e.Prime)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin
      (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
        (rsaHashSetup gen) rsaHash validRSAHashInput)
      (fun n t A => WithinRSAHashCollisionTimeUpTo maxHashLen n t A ∧
        WithinRSATimeUpTo maxRSALen n (redTime n t) (rsaHashToRSA A))
      (fun n t => ε_unit n (redTime n t)) := by
  rintro n t A ⟨_, hred⟩
  exact (succProbability_collisionGameFor_rsaHash_le_rsaUnitInversionGame gen A n (hprime n)).trans
    (hunit n (redTime n t) (rsaHashToRSA A) hred)

/-- **Concrete Theorem 10.7 (from full RSA):** when `desc.e` is prime on `(gen n).support`,
concrete `WithinRSATimeUpTo maxRSALen` full-RSA security transfers to concrete collision resistance
of `rsaHash` with factor `1` and loss `0` via `unitRSAToRSA ∘ rsaHashToRSA`. -/
theorem succWithin_rsaHash_of_rsa
    (gen : RSAGen) (maxRSALen maxHashLen : ℕ → ℕ) {ε_rsa : ℕ → ℕ → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) (WithinRSATimeUpTo maxRSALen) ε_rsa)
    (hprime : ∀ n, ∀ desc ∈ (gen n).support, desc.e.Prime)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin
      (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
        (rsaHashSetup gen) rsaHash validRSAHashInput)
      (fun n t A => WithinRSAHashCollisionTimeUpTo maxHashLen n t A ∧
        WithinRSATimeUpTo maxRSALen n (redTime n t) (unitRSAToRSA (rsaHashToRSA A)))
      (fun n t => ε_rsa n (redTime n t)) := by
  rintro n t A ⟨_, hred⟩
  exact (succProbability_collisionGameFor_rsaHash_le_rsaInversionGame gen A n (hprime n)).trans
    (hrsa n (redTime n t) (unitRSAToRSA (rsaHashToRSA A)) hred)

/-- **Scalar `(t, ε)` RSA-Hash collision bound for any uniform strict PPT collision finder:** under
concrete `WithinRSATimeUpTo maxLen` security, every uniform strict PPT `CollisionFinderFor
RSAHashKey` admits a monotone polynomial schedule `T_red` bounding its collision probability by
`ε_rsa n (T_red (maxLen n))`. -/
theorem succProbability_rsaHash_le_of_rsaWithinTimeUpTo
    (gen : RSAGen) (maxLen : ℕ → ℕ) {ε_rsa : ℕ → ℕ → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) (WithinRSATimeUpTo maxLen) ε_rsa)
    (hprime : ∀ n, ∀ desc ∈ (gen n).support, desc.e.Prime)
    {A : CollisionFinderFor RSAHashKey}
    (hA : IsPPTOn encRSAHashKeyInput encBitPair (fun p => A p.1 p.2)) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, Game.succProbability
          (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
            (rsaHashSetup gen) rsaHash validRSAHashInput A n) ≤
        ε_rsa n (T_red (maxLen n)) := by
  obtain ⟨T_red, hmono, hpoly, hwithin⟩ :=
    exists_withinRSATimeUpTo_unitRSAToRSA_rsaHashToRSA maxLen hA
  refine ⟨T_red, hmono, hpoly, fun n => ?_⟩
  exact (succProbability_collisionGameFor_rsaHash_le_rsaInversionGame gen A n (hprime n)).trans
    (hrsa n (T_red (maxLen n)) (unitRSAToRSA (rsaHashToRSA A)) (hwithin n))

/-! ### Concrete RSA-to-factoring hierarchy and trapdoor equivalence -/

/-- **Concrete `RSA → KeyRecovery`:** concrete `WithinRSATimeUpTo` RSA inversion security transfers
to concrete private-exponent recovery security with factor `1` via `keyRecoveryToRSA`. -/
theorem succWithin_rsaKeyRecovery_of_rsa
    (gen : RSAGen) (maxRSALen maxKeyLen : ℕ → ℕ) {ε_rsa : ℕ → ℕ → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) (WithinRSATimeUpTo maxRSALen) ε_rsa)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin (rsaKeyRecoveryGame gen)
      (fun n t K => WithinRSAKeyRecoveryTimeUpTo maxKeyLen n t K ∧
        WithinRSATimeUpTo maxRSALen n (redTime n t) (keyRecoveryToRSA K))
      (fun n t => ε_rsa n (redTime n t)) := by
  rintro n t K ⟨_, hred⟩
  exact (succProbability_rsaKeyRecoveryGame_le gen K n).trans
    (hrsa n (redTime n t) (keyRecoveryToRSA K) hred)

/-- **Concrete `KeyRecovery → Totient`:** concrete `WithinRSAKeyRecoveryTimeUpTo` private-exponent
recovery security transfers to concrete Euler totient security with factor `1` via
`totientToKeyRecovery`. -/
theorem succWithin_totient_of_rsaKeyRecovery
    (gen : RSAGen) (maxKeyLen maxTotLen : ℕ → ℕ) {ε_key : ℕ → ℕ → ℝ≥0}
    (hkey : Game.SuccWithin (rsaKeyRecoveryGame gen)
      (WithinRSAKeyRecoveryTimeUpTo maxKeyLen) ε_key)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin (totientGame gen)
      (fun n t T => WithinRSATotientTimeUpTo maxTotLen n t T ∧
        WithinRSAKeyRecoveryTimeUpTo maxKeyLen n (redTime n t) (totientToKeyRecovery T))
      (fun n t => ε_key n (redTime n t)) := by
  rintro n t T ⟨_, hred⟩
  exact (succProbability_totientGame_le_rsaKeyRecoveryGame gen T n).trans
    (hkey n (redTime n t) (totientToKeyRecovery T) hred)

/-- **Concrete `Factoring → Totient`:** concrete `WithinRSAFactoringTimeUpTo` modulus factoring
security transfers to concrete Euler totient security with factor `1` via `totientToFactor`. -/
theorem succWithin_totient_of_modulusFactoring
    (gen : RSAGen) (maxFacLen maxTotLen : ℕ → ℕ) {ε_fac : ℕ → ℕ → ℝ≥0}
    (hfac : Game.SuccWithin
      (modulusFactoringGame (fun n => (gen n).map RSADesc.modulus))
      (WithinRSAFactoringTimeUpTo maxFacLen) ε_fac)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin (totientGame gen)
      (fun n t T => WithinRSATotientTimeUpTo maxTotLen n t T ∧
        WithinRSAFactoringTimeUpTo maxFacLen n (redTime n t) (totientToFactor T))
      (fun n t => ε_fac n (redTime n t)) := by
  rintro n t T ⟨_, hred⟩
  exact (succProbability_totientGame_le gen T n).trans
    (hfac n (redTime n t) (totientToFactor T) hred)

/-- **Concrete `Totient → Factoring`:** concrete `WithinRSATotientTimeUpTo` Euler totient security
transfers back to concrete modulus factoring security with factor `1` via `factorToTotient`. -/
theorem succWithin_modulusFactoring_of_totient
    (gen : RSAGen) (maxTotLen maxFacLen : ℕ → ℕ) {ε_tot : ℕ → ℕ → ℝ≥0}
    (htot : Game.SuccWithin (totientGame gen) (WithinRSATotientTimeUpTo maxTotLen) ε_tot)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin (modulusFactoringGame (fun n => (gen n).map RSADesc.modulus))
      (fun n t F => WithinRSAFactoringTimeUpTo maxFacLen n t F ∧
        WithinRSATotientTimeUpTo maxTotLen n (redTime n t) (factorToTotient F))
      (fun n t => ε_tot n (redTime n t)) := by
  rintro n t F ⟨_, hred⟩
  rw [← totientGame_factorToTotient gen F n]
  exact htot n (redTime n t) (factorToTotient F) hred

/-- **Concrete `RSA → Factoring`:** concrete `WithinRSATimeUpTo` RSA inversion security transfers
directly to concrete modulus factoring security with factor `1` via `factorToRSA`. -/
theorem succWithin_modulusFactoring_of_rsa
    (gen : RSAGen) (maxRSALen maxFacLen : ℕ → ℕ) {ε_rsa : ℕ → ℕ → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) (WithinRSATimeUpTo maxRSALen) ε_rsa)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin (modulusFactoringGame (fun n => (gen n).map RSADesc.modulus))
      (fun n t F => WithinRSAFactoringTimeUpTo maxFacLen n t F ∧
        WithinRSATimeUpTo maxRSALen n (redTime n t) (factorToRSA F))
      (fun n t => ε_rsa n (redTime n t)) := by
  rintro n t F ⟨_, hred⟩
  exact (succProbability_modulusFactoringGame_le_rsaInversionGame gen F n).trans
    (hrsa n (redTime n t) (factorToRSA F) hred)

/-- Exact concrete `Game.SuccWithin` equivalence between `rsaTrapdoor` one-wayness (`owGame`) and
`rsaInversionGame`. -/
theorem succWithin_rsaTrapdoor_iff_rsaInversion {Res : Type*}
    (gen : RSAGen)
    (Within : ℕ → Res → RSAInverter → Prop)
    (ε : ℕ → Res → ℝ≥0) :
    Game.SuccWithin (fun A n => (rsaTrapdoor (gen n)).owGame (A n)) Within ε ↔
      Game.SuccWithin (rsaInversionGame gen) Within ε := by
  have hgame (A : RSAInverter) (n : ℕ) :
      (rsaTrapdoor (gen n)).owGame (A n) = rsaInversionGame gen A n :=
    (rsaInversionGame_eq gen A n).symm
  simp only [Game.SuccWithin, hgame]

/-! ### Concrete RSA signature attack bounds (non-vacuity separation) -/

/-- **Concrete 0-query existential forgery on unhashed RSA signatures:**
`unhashedRSAExistentialForger` wins Attack Game 13.1 (`eufCmaExperiment`) with exact success
probability `1` and `0` signing queries (`isQueryBounded_unhashedRSAExistentialForger`). -/
theorem succProbability_eufCma_unhashedRSAExistentialForger (desc : RSADesc)
    (pick : ProbComp (Fin desc.modulus)) :
    Game.succProbability (ProbComp.eval ((unhashedRSASignature desc).eufCmaExperiment
      fun _ => unhashedRSAExistentialForger desc.publicKey pick)) = 1 ∧
      (unhashedRSAExistentialForger desc.publicKey pick).IsQueryBounded 0 := by
  refine ⟨?_, isQueryBounded_unhashedRSAExistentialForger desc.publicKey pick⟩
  rw [eval_eufCmaExperiment_unhashedRSAExistentialForger]
  simp [Game.succProbability]

/-- **Concrete 1-query universal forgery on unhashed RSA signatures (blinding factor `N - 1`):**
`unhashedRSAUniversalForger` forges any target message `m` with exact probability `1` using at most
`1` signing query (`isQueryBounded_unhashedRSAUniversalForger`). -/
theorem succProbability_eufCma_unhashedRSAUniversalForger_sub_one (desc : RSADesc)
    (m : Fin desc.modulus) :
    Game.succProbability (ProbComp.eval ((unhashedRSASignature desc).eufCmaExperiment
      fun _ => unhashedRSAUniversalForger desc.publicKey m (pure (desc.modulus - 1)))) = 1 ∧
      (unhashedRSAUniversalForger desc.publicKey m (pure (desc.modulus - 1))).IsQueryBounded 1 := by
  refine ⟨?_, isQueryBounded_unhashedRSAUniversalForger desc.publicKey m _⟩
  rw [eval_eufCmaExperiment_unhashedRSAUniversalForger_sub_one]
  simp [Game.succProbability]

/-- **Concrete 1-query universal forgery on unhashed RSA signatures (uniform blinding unit):** on
any unit message `m`, drawing `r` uniformly from `(ZMod N)ˣ` achieves exact forgery probability
`1 - (Nat.totient desc.modulus : ℝ≥0)⁻¹` in at most `1` signing query. -/
theorem succProbability_eufCma_unhashedRSAUniversalForger_uniform (desc : RSADesc)
    {m : Fin desc.modulus} (hm : Nat.Coprime m desc.modulus) :
    Game.succProbability (ProbComp.eval ((unhashedRSASignature desc).eufCmaExperiment fun _ =>
      unhashedRSAUniversalForger desc.publicKey m
        ((fun u => (desc.unitResidue u : ℕ)) <$> ProbComp.uniform (ZMod desc.modulus)ˣ))) =
      1 - (Nat.totient desc.modulus : ℝ≥0)⁻¹ := by
  set g : Game := ProbComp.eval ((unhashedRSASignature desc).eufCmaExperiment fun _ =>
    unhashedRSAUniversalForger desc.publicKey m
      ((fun u => (desc.unitResidue u : ℕ)) <$> ProbComp.uniform (ZMod desc.modulus)ˣ))
  have hfalse : g false = (Nat.totient desc.modulus : ℝ≥0∞)⁻¹ :=
    eval_eufCmaExperiment_unhashedRSAUniversalForger_uniform desc hm
  have hsum : g true + g false = 1 := PMF.apply_true_add_apply_false g
  have htot_pos : (0 : ℝ≥0) < (Nat.totient desc.modulus : ℝ≥0) := by
    exact_mod_cast Nat.totient_pos.mpr desc.modulus_pos
  have htot_ne : (Nat.totient desc.modulus : ℝ≥0) ≠ 0 := htot_pos.ne'
  have hfalse_nn : (g false).toNNReal = (Nat.totient desc.modulus : ℝ≥0)⁻¹ := by
    rw [hfalse, ← ENNReal.coe_natCast, ← ENNReal.coe_inv htot_ne, ENNReal.toNNReal_coe]
  have hsum_nn : Game.succProbability g + (g false).toNNReal = 1 := by
    unfold Game.succProbability
    rw [← ENNReal.toNNReal_add (PMF.apply_ne_top g true) (PMF.apply_ne_top g false), hsum]
    simp
  rw [hfalse_nn] at hsum_nn
  exact eq_tsub_of_add_eq hsum_nn

/-- **Concrete 2-query multiplicative forgery on `rsaSignature desc H`:** whenever three messages
satisfy `H m₃ ≡ H m₁ * H m₂ [MOD N]` with `m₃ ≠ m₁` and `m₃ ≠ m₂`, `rsaMultiplicativeForger` wins
Attack Game 13.1 with exact probability `1` in at most `2` signing queries. -/
theorem succProbability_eufCma_rsaMultiplicativeForger {M : Type} [DecidableEq M]
    (desc : RSADesc) (H : M → ℕ) {m₁ m₂ m₃ : M}
    (hH : H m₃ ≡ H m₁ * H m₂ [MOD desc.modulus]) (h₁ : m₃ ≠ m₁) (h₂ : m₃ ≠ m₂) :
    Game.succProbability (ProbComp.eval ((rsaSignature desc H).eufCmaExperiment
      fun pk => rsaMultiplicativeForger pk m₁ m₂ m₃)) = 1 ∧
      (rsaMultiplicativeForger desc.publicKey m₁ m₂ m₃).IsQueryBounded 2 := by
  refine ⟨?_, isQueryBounded_rsaMultiplicativeForger desc.publicKey m₁ m₂ m₃⟩
  rw [eval_eufCmaExperiment_rsaMultiplicativeForger desc H hH h₁ h₂]
  simp [Game.succProbability]

/-- **Concrete separation for unhashed RSA signatures:** no concrete bound `ε q < 1` can hold for
`unhashedRSASignature desc` even against `0`-query forgers. -/
theorem not_succWithin_unhashedRSA_zeroQuery_lt_one (desc : RSADesc)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ε 0 0 < 1) :
    ¬ Game.SuccWithin
      (fun (F : RSAPublicKey → ProbOracleComp (fun _ : Fin desc.modulus => ℕ)
          (Fin desc.modulus × ℕ)) _ =>
        ProbComp.eval ((unhashedRSASignature desc).eufCmaExperiment F))
      (fun _ q F => (F desc.publicKey).IsQueryBounded q) ε := by
  intro hsec
  let pick : ProbComp (Fin desc.modulus) := pure ⟨0, desc.modulus_pos⟩
  have ⟨h1, hq⟩ := succProbability_eufCma_unhashedRSAExistentialForger desc pick
  have hle := hsec 0 0 (fun _ => unhashedRSAExistentialForger desc.publicKey pick) hq
  rw [h1] at hle
  exact not_lt_of_ge hle hε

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

/-- **Non-vacuity:** no concrete RSA bound `ε n t < 1` can hold on a fixed-key generator
`fun _ => PMF.pure desc`. -/
theorem not_succWithin_rsa_pure_lt_one (desc : RSADesc) (maxLen : ℕ → ℕ)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ n t, ε n t < 1) :
    ¬ Game.SuccWithin (rsaInversionGame (fun _ => PMF.pure desc))
      (WithinRSATimeUpTo maxLen) ε := by
  intro hsec
  obtain ⟨T, _, _, hwithin⟩ :=
    exists_withinRSATimeUpTo maxLen (isPPT_trapdoorRSAInverter desc)
  have h1 := succProbability_rsaInversionGame_trapdoorRSAInverter desc 0
  have hle := hsec 0 (T (maxLen 0)) (trapdoorRSAInverter desc) (hwithin 0)
  rw [h1] at hle
  exact not_lt_of_ge hle (hε 0 (T (maxLen 0)))

/-! ### Concrete-to-asymptotic recovery -/

/-- Concrete `WithinRSATime` security recovers asymptotic `RSAOneWay gen`. -/
theorem rsaOneWay_of_withinRSATime {gen : RSAGen}
    {ε_rsa : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) WithinRSATime ε_rsa)
    (hneg : ∀ T : ℕ → ℕ, Monotone T → PolynomiallyBounded T →
      Negligible (fun n => ε_rsa n T)) :
    RSAOneWay gen := by
  intro A hA
  obtain ⟨T, hmono, hpoly, hwithin⟩ := exists_withinRSATime hA
  exact negligible_of_le (hneg T hmono hpoly) fun n => hrsa n T A (hwithin n)

/-- Concrete scalar `WithinRSATimeUpTo maxLen` security along a polynomially bounded length
schedule `maxLen` recovers asymptotic `RSAOneWay gen`. -/
theorem rsaOneWay_of_withinRSATimeUpTo {gen : RSAGen}
    {maxLen : ℕ → ℕ} (hmax : PolynomiallyBounded maxLen)
    {ε_rsa : ℕ → ℕ → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) (WithinRSATimeUpTo maxLen) ε_rsa)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε_rsa n (T n))) :
    RSAOneWay gen := by
  intro A hA
  obtain ⟨T, _, hpoly, hwithin⟩ := exists_withinRSATimeUpTo maxLen hA
  exact negligible_of_le (hneg (fun n => T (maxLen n)) (hpoly.comp hmax)) fun n =>
    hrsa n (T (maxLen n)) A (hwithin n)

/-- Concrete `WithinRSATime` security recovers asymptotic `RSAUnitOneWay gen`. -/
theorem rsaUnitOneWay_of_withinRSATime {gen : RSAGen}
    {ε_rsa : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) WithinRSATime ε_rsa)
    (hneg : ∀ T : ℕ → ℕ, Monotone T → PolynomiallyBounded T →
      Negligible (fun n => ε_rsa n T)) :
    RSAUnitOneWay gen :=
  (rsaOneWay_of_withinRSATime hrsa hneg).rsaUnitOneWay

/-- Concrete `WithinRSATime` security recovers asymptotic collision resistance of `rsaHash`. -/
theorem collisionResistantForOn_rsaHash_of_withinRSATime {gen : RSAGen}
    {ε_rsa : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) WithinRSATime ε_rsa)
    (hneg : ∀ T : ℕ → ℕ, Monotone T → PolynomiallyBounded T →
      Negligible (fun n => ε_rsa n T))
    (hprime : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, desc.e.Prime) :
    CollisionResistantForOn (Param := RSAHashKey) (Digest := fun _ => ℕ)
      encRSAHashKey (rsaHashSetup gen) rsaHash validRSAHashInput :=
  (rsaOneWay_of_withinRSATime hrsa hneg).collisionResistantForOn_rsaHash hprime

/-- Concrete `WithinRSATime` security recovers asymptotic `RSAKeyRecoveryHard gen`. -/
theorem rsaKeyRecoveryHard_of_withinRSATime {gen : RSAGen}
    {ε_rsa : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) WithinRSATime ε_rsa)
    (hneg : ∀ T : ℕ → ℕ, Monotone T → PolynomiallyBounded T →
      Negligible (fun n => ε_rsa n T)) :
    RSAKeyRecoveryHard gen :=
  (rsaOneWay_of_withinRSATime hrsa hneg).rsaKeyRecoveryHard

/-- Concrete `WithinRSATime` security recovers asymptotic `TotientHard gen`. -/
theorem totientHard_of_withinRSATime {gen : RSAGen}
    {ε_rsa : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) WithinRSATime ε_rsa)
    (hneg : ∀ T : ℕ → ℕ, Monotone T → PolynomiallyBounded T →
      Negligible (fun n => ε_rsa n T)) :
    TotientHard gen :=
  (rsaOneWay_of_withinRSATime hrsa hneg).totientHard

/-- Concrete `WithinRSATime` security recovers asymptotic `ModulusFactoringHard` on RSA moduli. -/
theorem modulusFactoringHard_of_withinRSATime {gen : RSAGen}
    {ε_rsa : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) WithinRSATime ε_rsa)
    (hneg : ∀ T : ℕ → ℕ, Monotone T → PolynomiallyBounded T →
      Negligible (fun n => ε_rsa n T)) :
    ModulusFactoringHard (fun n => (gen n).map RSADesc.modulus) :=
  (rsaOneWay_of_withinRSATime hrsa hneg).modulusFactoringHard

/-- Concrete `WithinRSATime` security recovers asymptotic `AnonKESecure` for `rsaKeyExchange`. -/
theorem rsaKeyExchange_anonKESecure_of_withinRSATime {gen : RSAGen}
    {ε_rsa : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) WithinRSATime ε_rsa)
    (hneg : ∀ T : ℕ → ℕ, Monotone T → PolynomiallyBounded T →
      Negligible (fun n => ε_rsa n T)) :
    (rsaKeyExchange gen).AnonKESecure
      (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
      (fun t => t.publicKey.encResidue) :=
  (rsaKeyExchange_anonKESecure_iff_rsaOneWay gen).mpr (rsaOneWay_of_withinRSATime hrsa hneg)

end Cslib.Crypto.RSAConcrete
