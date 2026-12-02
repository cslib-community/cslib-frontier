/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.Field.ZMod

/-!
# Verifiably encrypted BLS signatures (BGLS)

This module formalizes the algebraic and exact-`PMF` core of Boneh–Gentry–Lynn–Shacham (BGLS)
verifiably encrypted signatures (EUROCRYPT 2003) for optimistic fair exchange over additive
`ZMod q`-modules `G₁`, `G₂`, and `GT` equipped with an asymmetric bilinear pairing
`pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT`.

In additive notation, the signer holds secret key `skS : ZMod q` and public key `pkS = skS • g₂`,
while the adjudicator holds secret key `skA : ZMod q` and matched public-key pair
`(pkA₁, pkA₂) = (skA • g₁, skA • g₂)` validated by `pair pkA₁ g₂ = pair g₁ pkA₂`
(`Params.AdjudicatorKeyValid`). For a message digest `h : G₁` (representing `H(m)`) and blinding
scalar `r : ZMod q`, a verifiably encrypted signature is the pair `⟨ω, μ⟩ : VES G₁` with
`ω = skS • h + r • pkA₁` and `μ = r • g₁` (`Params.createVES`). Anyone can check validity via
`pair ω g₂ = pair h pkS + pair μ pkA₂` (`Params.verifyVES`) and publicly rerandomize it via
`⟨ω + r' • pkA₁, μ + r' • g₁⟩` (`Params.reRand`). In case of dispute, the adjudicator extracts an
ordinary BLS signature via `adjudicate skA ⟨ω, μ⟩ = ω - skA • μ`.

## Scope

* All algebraic identities — honest VES verification (`Params.verifyVES_createVES`), universal
  adjudication soundness even for adversarially crafted valid ciphertexts
  (`Params.verifyBLS_adjudicate_of_verifyVES`), uniqueness under left non-degeneracy
  (`Params.adjudicate_eq_sign_of_verifyVES`), public rerandomization soundness and invariance
  (`Params.verifyVES_reRand`, `adjudicate_reRand`), `Finset`-indexed multi-signer aggregation
  compatibility (`aggregateVES`, `Params.verifyAggVES_aggregateVES`,
  `Params.verifyAggBLS_adjudicate_of_verifyAggVES`, `adjudicate_aggregateVES`,
  `Params.adjudicate_eq_sum_sign_of_verifyAggVES`), and the zero-adjudicator degeneracy boundary
  (`Params.verifyVES_zero_adjudicator_iff`) — hold over arbitrary modulus `q : ℕ`.
* Exact `PMF` rerandomization hiding is proved both generally for any ciphertext whose blinding
  component lies in `⟨g₁⟩` (`Params.reRandDist_eq_createVESDist_of_eq_smul`, `[NeZero q]`) and for
  every valid ciphertext in a prime-order cyclic group (`Params.reRandDist_eq_createVESDist`,
  `[Fact q.Prime]`, `Fintype.card G₁ = q`, `g₁ ≠ 0`, `LeftNondegenerate`). Under the same
  prime-order hypotheses, `Params.createVESDist` is exact uniform over `Params.validVESFinset` of
  cardinality `q` (`Params.card_validVESFinset`, `Params.createVESDist_eq_uniform_valid`).
  Conversely, if `ves.mu` lies outside `⟨g₁⟩` (e.g., in a non-cyclic cofactor group), rerandomizing
  `ves` never matches `Params.createVESDist` (`Params.reRandDist_ne_createVESDist_of_not_smul`).
* Asymptotic polynomial-time-encoded pairing families are modeled separately in
  `CslibFrontier.Crypto.Computational.Pairing` (`Cslib.Crypto.PairingGroupFamily`). This module
  isolates the fixed-group algebraic and exact-`PMF` core and does not formalize computational
  co-CDH unforgeability or opacity reductions, aggregate-signature rogue-key defenses (distinct
  messages or proofs of possession), random-oracle hashing, or Turing-machine PPT encodings.

## Main definitions

* `Cslib.Crypto.VerifiablyEncryptedSig.Params`: fixed bilinear pairing-group parameters
  `(g₁, g₂, pair)` over additive `ZMod q`-modules.
* `Cslib.Crypto.VerifiablyEncryptedSig.VES`: verifiably encrypted signature pair `(omega, mu)`.
* `Cslib.Crypto.VerifiablyEncryptedSig.adjudicate`: adjudicator extraction `ω - skA • μ`.
* `Cslib.Crypto.VerifiablyEncryptedSig.aggregateVES`: componentwise `Finset` aggregation of VES
  ciphertexts.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.AdjudicatorKeyValid`: cross-group consistency
  predicate `pair pkA₁ g₂ = pair g₁ pkA₂` for the adjudicator's public key pair.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.LeftNondegenerate`: trivial-kernel predicate
  `∀ x, pair x g₂ = 0 → x = 0`.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.verifyBLS`: BLS verification equation
  `pair σ g₂ = pair h pkS`.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.createVES`: creates a VES on digest `h` using
  randomness `r`.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.verifyVES`: checks the VES pairing equation.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.reRand`: publicly rerandomizes a VES using `pkA₁`.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.verifyAggBLS`: aggregate BLS verification equation.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.verifyAggVES`: aggregate VES verification equation.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.validVESFinset`: finite set of all valid VES values
  for `(pkS, pkA₂, h)`.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.createVESDist`: exact distribution of `createVES`
  under uniform `r : ZMod q`.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.reRandDist`: exact distribution of `reRand` under
  uniform `r' : ZMod q`.

## Main results

* `Cslib.Crypto.VerifiablyEncryptedSig.adjudicate_reRand`: public rerandomization leaves
  adjudication invariant.
* `Cslib.Crypto.VerifiablyEncryptedSig.adjudicate_aggregateVES`: adjudication commutes with
  `Finset` VES aggregation.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.adjudicatorKeyValid_of_sk`: matched keys
  `(skA • g₁, skA • g₂)` satisfy `AdjudicatorKeyValid`.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.verifyVES_createVES`: completeness of `createVES`.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.verifyAggVES_aggregateVES`: aggregating valid VES
  ciphertexts produces a valid aggregate VES.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.verifyAggBLS_adjudicate_of_verifyAggVES`:
  adjudicating any valid aggregate VES yields a valid aggregate BLS signature.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.verifyBLS_adjudicate_of_verifyVES`: adjudicating any
  valid VES yields a valid BLS signature.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.adjudicate_eq_sum_sign_of_verifyAggVES`: under
  `LeftNondegenerate`, adjudicating any valid aggregate VES uniquely recovers the sum of signatures.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.adjudicate_eq_sign_of_verifyVES`: under
  `LeftNondegenerate`, adjudicating any valid VES uniquely recovers `skS • h`.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.verifyVES_reRand`: public rerandomization preserves
  `verifyVES`.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.verifyVES_zero_adjudicator_iff`: with `pkA₂ = 0`,
  `verifyVES` reduces to plain BLS verification on `ves.omega`.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.leftNondegenerate_of_pair_ne_zero`: prime-order
  cyclicity and `pair g₁ g₂ ≠ 0` imply `LeftNondegenerate`.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.reRandDist_eq_createVESDist_of_eq_smul`: exact `PMF`
  rerandomization hiding whenever `ves.mu ∈ ⟨g₁⟩` and `adjudicate skA ves = skS • h`.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.reRandDist_eq_createVESDist`: exact `PMF`
  rerandomization hiding for every valid VES in a prime-order cyclic group.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.card_validVESFinset`: the set of valid VES values in
  a prime-order cyclic group has cardinality `q`.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.createVESDist_eq_uniform_valid`: `createVESDist` is
  uniform over `validVESFinset`.
* `Cslib.Crypto.VerifiablyEncryptedSig.Params.reRandDist_ne_createVESDist_of_not_smul`: failure of
  rerandomization hiding when `ves.mu ∉ ⟨g₁⟩`.

## References

* D. Boneh, C. Gentry, B. Lynn, and H. Shacham, *Aggregate and Verifiably Encrypted Signatures from
  Bilinear Maps*, EUROCRYPT 2003.
-/

public section

namespace Cslib.Crypto.VerifiablyEncryptedSig

open Cslib.Probability

/-- Public pairing-group parameters for BGLS verifiably encrypted signatures over additive
`ZMod q`-modules `G₁`, `G₂`, and `GT`. -/
structure Params (G₁ G₂ GT : Type*) (q : ℕ)
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Generator of the first source group `G₁` (signatures and blinding factors). -/
  g₁ : G₁
  /-- Generator of the second source group `G₂` (verification keys). -/
  g₂ : G₂
  /-- Asymmetric bilinear pairing `G₁ × G₂ → GT`, expressed as a `ZMod q`-bilinear map. -/
  pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT

/-- A verifiably encrypted BLS signature `(ω, μ) ∈ G₁ × G₁`, encrypting `σ = skS • h` under the
adjudicator's key as `ω = σ + r • pkA₁`, `μ = r • g₁`. -/
structure VES (G₁ : Type*) where
  /-- Masked signature component `ω = skS • h + r • pkA₁`. -/
  omega : G₁
  /-- Blinding component `μ = r • g₁`. -/
  mu : G₁

/-- Decidable componentwise equality on `VES`. -/
instance instDecidableEqVES {G₁ : Type*} [DecidableEq G₁] : DecidableEq (VES G₁) :=
  fun a b =>
    match decEq a.omega b.omega, decEq a.mu b.mu with
    | isTrue hω, isTrue hμ => isTrue (by cases a; cases b; congr)
    | isFalse hω, _ => isFalse (fun h => hω (congrArg VES.omega h))
    | _, isFalse hμ => isFalse (fun h => hμ (congrArg VES.mu h))

/-- Finite enumeration of `VES G₁`, inherited from `G₁ × G₁`. -/
instance instFintypeVES {G₁ : Type*} [Fintype G₁] : Fintype (VES G₁) :=
  Fintype.ofEquiv (G₁ × G₁)
    { toFun := fun p => match p with | (ω, μ) => ⟨ω, μ⟩
      invFun := fun v => (v.omega, v.mu)
      left_inv := fun p => by cases p; rfl
      right_inv := fun v => by cases v; rfl }

/-- Adjudicator extraction: given secret key `skA : ZMod q`, recovers `ω - skA • μ`. -/
@[expose] def adjudicate {G₁ : Type*} {q : ℕ} [AddCommGroup G₁] [Module (ZMod q) G₁]
    (skA : ZMod q) (ves : VES G₁) : G₁ :=
  ves.omega - skA • ves.mu

/-- Componentwise aggregation of a finite family of verifiably encrypted signatures sharing an
adjudicator key. -/
@[expose] def aggregateVES {ι G₁ : Type*} [AddCommMonoid G₁]
    (s : Finset ι) (ves : ι → VES G₁) : VES G₁ :=
  ⟨∑ i ∈ s, (ves i).omega, ∑ i ∈ s, (ves i).mu⟩

namespace Params

section Algebraic

variable {G₁ G₂ GT : Type*} {q : ℕ}
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]
variable (P : Params G₁ G₂ GT q)

/-- Consistency predicate for an asymmetric adjudicator public-key pair `(pkA₁, pkA₂)`: ensures
both components share the same discrete logarithm relative to `(g₁, g₂)`. -/
@[expose] def AdjudicatorKeyValid (pkA₁ : G₁) (pkA₂ : G₂) : Prop :=
  P.pair pkA₁ P.g₂ = P.pair P.g₁ pkA₂

/-- Decidability of `AdjudicatorKeyValid` when `GT` has decidable equality. -/
instance instDecidableAdjudicatorKeyValid [DecidableEq GT]
    (pkA₁ : G₁) (pkA₂ : G₂) : Decidable (P.AdjudicatorKeyValid pkA₁ pkA₂) :=
  inferInstanceAs (Decidable (P.pair pkA₁ P.g₂ = P.pair P.g₁ pkA₂))

/-- Left non-degeneracy of the pairing at `g₂`: the map `x ↦ pair x g₂` has trivial kernel. -/
@[expose] def LeftNondegenerate : Prop :=
  ∀ x : G₁, P.pair x P.g₂ = 0 → x = 0

/-- Standard BLS signature verification equation `pair σ g₂ = pair h pkS` for message digest `h`. -/
@[expose] def verifyBLS (pkS : G₂) (h σ : G₁) : Prop :=
  P.pair σ P.g₂ = P.pair h pkS

/-- Decidability of `verifyBLS` when `GT` has decidable equality. -/
instance instDecidableVerifyBLS [DecidableEq GT]
    (pkS : G₂) (h σ : G₁) : Decidable (P.verifyBLS pkS h σ) :=
  inferInstanceAs (Decidable (P.pair σ P.g₂ = P.pair h pkS))

/-- Creates a verifiably encrypted signature on message digest `h : G₁` using signer secret key
`skS`, adjudicator `G₁`-key `pkA₁`, and blinding scalar `r`. -/
@[expose] def createVES (skS : ZMod q) (pkA₁ h : G₁) (r : ZMod q) : VES G₁ :=
  ⟨skS • h + r • pkA₁, r • P.g₁⟩

/-- Verifies a verifiably encrypted signature `ves` against signer key `pkS`, adjudicator `G₂`-key
`pkA₂`, and message digest `h`. -/
@[expose] def verifyVES (pkS pkA₂ : G₂) (h : G₁) (ves : VES G₁) : Prop :=
  P.pair ves.omega P.g₂ = P.pair h pkS + P.pair ves.mu pkA₂

/-- Decidability of `verifyVES` when `GT` has decidable equality. -/
instance instDecidableVerifyVES [DecidableEq GT]
    (pkS pkA₂ : G₂) (h : G₁) (ves : VES G₁) : Decidable (P.verifyVES pkS pkA₂ h ves) :=
  inferInstanceAs (Decidable (P.pair ves.omega P.g₂ = P.pair h pkS + P.pair ves.mu pkA₂))

/-- Publicly rerandomizes `ves` using fresh blinding scalar `r'` and the adjudicator's `G₁`-key
`pkA₁`. -/
@[expose] def reRand (pkA₁ : G₁) (r' : ZMod q) (ves : VES G₁) : VES G₁ :=
  ⟨ves.omega + r' • pkA₁, ves.mu + r' • P.g₁⟩

/-- Aggregate BLS verification equation over a finite index set `s`. -/
@[expose] def verifyAggBLS {ι : Type*} (s : Finset ι) (pkS : ι → G₂) (h : ι → G₁) (σ : G₁) :
    Prop :=
  P.pair σ P.g₂ = ∑ i ∈ s, P.pair (h i) (pkS i)

/-- Decidability of `verifyAggBLS` when `GT` has decidable equality. -/
instance instDecidableVerifyAggBLS {ι : Type*} [DecidableEq GT]
    (s : Finset ι) (pkS : ι → G₂) (h : ι → G₁) (σ : G₁) :
    Decidable (P.verifyAggBLS s pkS h σ) :=
  inferInstanceAs (Decidable (P.pair σ P.g₂ = ∑ i ∈ s, P.pair (h i) (pkS i)))

/-- Aggregate VES verification equation over a finite index set `s` sharing adjudicator key
`pkA₂`. -/
@[expose] def verifyAggVES {ι : Type*} (s : Finset ι) (pkS : ι → G₂) (pkA₂ : G₂)
    (h : ι → G₁) (ves : VES G₁) : Prop :=
  P.pair ves.omega P.g₂ = (∑ i ∈ s, P.pair (h i) (pkS i)) + P.pair ves.mu pkA₂

/-- Decidability of `verifyAggVES` when `GT` has decidable equality. -/
instance instDecidableVerifyAggVES {ι : Type*} [DecidableEq GT]
    (s : Finset ι) (pkS : ι → G₂) (pkA₂ : G₂) (h : ι → G₁) (ves : VES G₁) :
    Decidable (P.verifyAggVES s pkS pkA₂ h ves) :=
  inferInstanceAs
    (Decidable (P.pair ves.omega P.g₂ = (∑ i ∈ s, P.pair (h i) (pkS i)) + P.pair ves.mu pkA₂))

/-- Matched adjudicator public keys `(skA • g₁, skA • g₂)` satisfy `AdjudicatorKeyValid`. -/
theorem adjudicatorKeyValid_of_sk (skA : ZMod q) :
    P.AdjudicatorKeyValid (skA • P.g₁) (skA • P.g₂) := by
  rw [AdjudicatorKeyValid, LinearMap.map_smul₂, map_smul]

/-- Completeness: an honestly created VES passes `verifyVES` whenever the adjudicator's public-key
pair is consistent. -/
theorem verifyVES_createVES {skS r : ZMod q} {pkA₁ h : G₁} {pkA₂ : G₂}
    (hkey : P.AdjudicatorKeyValid pkA₁ pkA₂) :
    P.verifyVES (skS • P.g₂) pkA₂ h (P.createVES skS pkA₁ h r) := by
  rw [verifyVES, createVES, LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂,
    LinearMap.map_smul₂, map_smul, hkey]

/-- Aggregating individually valid VES ciphertexts under the same adjudicator key `pkA₂` yields a
valid aggregate VES. -/
theorem verifyAggVES_aggregateVES {ι : Type*} (s : Finset ι) {pkS : ι → G₂} {pkA₂ : G₂}
    {h : ι → G₁} {ves : ι → VES G₁}
    (hver : ∀ i ∈ s, P.verifyVES (pkS i) pkA₂ (h i) (ves i)) :
    P.verifyAggVES s pkS pkA₂ h (aggregateVES s ves) := by
  rw [verifyAggVES, aggregateVES, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => hver i hi

/-- Universal adjudication soundness for aggregate VES: adjudicating any valid aggregate VES
produces a valid aggregate BLS signature, regardless of how the ciphertext was produced. -/
theorem verifyAggBLS_adjudicate_of_verifyAggVES {ι : Type*} (s : Finset ι) {pkS : ι → G₂}
    {skA : ZMod q} {h : ι → G₁} {ves : VES G₁}
    (hver : P.verifyAggVES s pkS (skA • P.g₂) h ves) :
    P.verifyAggBLS s pkS h (adjudicate skA ves) := by
  rw [verifyAggVES, map_smul] at hver
  rw [verifyAggBLS, adjudicate, LinearMap.map_sub₂, LinearMap.map_smul₂, hver, add_sub_cancel_right]

/-- Universal adjudication soundness: adjudicating any valid VES (even adversarially crafted)
produces a valid ordinary BLS signature. -/
theorem verifyBLS_adjudicate_of_verifyVES {pkS : G₂} {skA : ZMod q} {h : G₁} {ves : VES G₁}
    (hver : P.verifyVES pkS (skA • P.g₂) h ves) :
    P.verifyBLS pkS h (adjudicate skA ves) := by
  simpa only [verifyAggBLS, verifyBLS, Finset.sum_singleton] using
    P.verifyAggBLS_adjudicate_of_verifyAggVES (s := ({()} : Finset Unit)) (pkS := fun _ => pkS)
      (h := fun _ => h) (by simpa only [verifyAggVES, verifyVES, Finset.sum_singleton] using hver)

/-- Uniqueness of aggregate adjudication: under left non-degeneracy, adjudicating any valid
aggregate VES recovers the exact sum of underlying BLS signatures. -/
theorem adjudicate_eq_sum_sign_of_verifyAggVES (hnd : P.LeftNondegenerate) {ι : Type*}
    (s : Finset ι) {skS : ι → ZMod q} {skA : ZMod q} {h : ι → G₁} {ves : VES G₁}
    (hver : P.verifyAggVES s (fun i => skS i • P.g₂) (skA • P.g₂) h ves) :
    adjudicate skA ves = ∑ i ∈ s, skS i • h i := by
  have hbls := P.verifyAggBLS_adjudicate_of_verifyAggVES s hver
  apply sub_eq_zero.mp
  apply hnd
  rw [LinearMap.map_sub₂, hbls, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, sub_self]

/-- Uniqueness of adjudication: under left non-degeneracy, adjudicating any valid VES recovers the
unique BLS signature `skS • h`. -/
theorem adjudicate_eq_sign_of_verifyVES (hnd : P.LeftNondegenerate) {skS skA : ZMod q}
    {h : G₁} {ves : VES G₁} (hver : P.verifyVES (skS • P.g₂) (skA • P.g₂) h ves) :
    adjudicate skA ves = skS • h := by
  simpa only [Finset.sum_singleton] using
    P.adjudicate_eq_sum_sign_of_verifyAggVES hnd (s := ({()} : Finset Unit)) (skS := fun _ => skS)
      (h := fun _ => h) (by simpa only [verifyAggVES, verifyVES, Finset.sum_singleton] using hver)

/-- Public rerandomization preserves VES validity whenever the adjudicator key pair is
consistent. -/
theorem verifyVES_reRand {pkS pkA₂ : G₂} {pkA₁ h : G₁} {r' : ZMod q} {ves : VES G₁}
    (hkey : P.AdjudicatorKeyValid pkA₁ pkA₂) (hver : P.verifyVES pkS pkA₂ h ves) :
    P.verifyVES pkS pkA₂ h (P.reRand pkA₁ r' ves) := by
  rw [verifyVES] at hver
  rw [verifyVES, reRand, LinearMap.map_add₂, LinearMap.map_add₂, LinearMap.map_smul₂,
    LinearMap.map_smul₂, hver, hkey, add_assoc]

/-- Degenerate zero-adjudicator boundary: when `pkA₂ = 0`, the blinding component drops out and
`verifyVES` collapses to plain BLS verification on `ves.omega`. -/
theorem verifyVES_zero_adjudicator_iff (pkS : G₂) (h : G₁) (ves : VES G₁) :
    P.verifyVES pkS 0 h ves ↔ P.verifyBLS pkS h ves.omega := by
  simp only [verifyVES, verifyBLS, map_zero, add_zero]

end Algebraic

end Params

/-- Public rerandomization under `skA • g₁` leaves the adjudicated signature unchanged. -/
theorem adjudicate_reRand {G₁ G₂ GT : Type*} {q : ℕ}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params G₁ G₂ GT q) (skA r' : ZMod q) (ves : VES G₁) :
    adjudicate skA (P.reRand (skA • P.g₁) r' ves) = adjudicate skA ves := by
  simp only [adjudicate, Params.reRand, smul_add, smul_comm skA r' P.g₁]
  abel

/-- Adjudicating an aggregated VES yields the sum of the individually adjudicated signatures. -/
theorem adjudicate_aggregateVES {ι G₁ : Type*} {q : ℕ} [AddCommGroup G₁] [Module (ZMod q) G₁]
    (s : Finset ι) (skA : ZMod q) (ves : ι → VES G₁) :
    adjudicate skA (aggregateVES s ves) = ∑ i ∈ s, adjudicate skA (ves i) := by
  simp only [adjudicate, aggregateVES, Finset.smul_sum, Finset.sum_sub_distrib]

namespace Params

section Distribution

variable {G₁ G₂ GT : Type*} {q : ℕ}
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]
variable (P : Params G₁ G₂ GT q)

/-- The finite set of all verifiably encrypted signatures accepted for `(pkS, pkA₂, h)`. -/
@[expose] def validVESFinset [Fintype G₁] [DecidableEq GT]
    (pkS pkA₂ : G₂) (h : G₁) : Finset (VES G₁) :=
  Finset.univ.filter (fun v => P.verifyVES pkS pkA₂ h v)

/-- Distribution of `createVES` when the blinding scalar `r` is drawn uniformly from `ZMod q`. -/
@[expose] noncomputable def createVESDist [NeZero q] (skS : ZMod q) (pkA₁ h : G₁) : PMF (VES G₁) :=
  (PMF.uniformOfFintype (ZMod q)).map (P.createVES skS pkA₁ h)

/-- Distribution of `reRand` when the fresh blinding scalar `r'` is drawn uniformly from
`ZMod q`. -/
@[expose] noncomputable def reRandDist [NeZero q] (pkA₁ : G₁) (ves : VES G₁) : PMF (VES G₁) :=
  (PMF.uniformOfFintype (ZMod q)).map (fun r' => P.reRand pkA₁ r' ves)

private theorem smul_g₁_surjective [Fact q.Prime] [Fintype G₁]
    (hcard : Fintype.card G₁ = q) (hg₁ : P.g₁ ≠ 0) :
    Function.Surjective (fun α : ZMod q => α • P.g₁) :=
  ((Fintype.bijective_iff_injective_and_card (fun α : ZMod q => α • P.g₁)).mpr
    ⟨smul_left_injective (ZMod q) hg₁, by rw [ZMod.card, hcard]⟩).surjective

/-- In a prime-order cyclic group `G₁` of cardinality `q` generated by `g₁ ≠ 0`, standard pairing
non-degeneracy `pair g₁ g₂ ≠ 0` implies `LeftNondegenerate`. -/
theorem leftNondegenerate_of_pair_ne_zero [Fact q.Prime] [Fintype G₁]
    (hcard : Fintype.card G₁ = q) (hg₁ : P.g₁ ≠ 0) (hpair : P.pair P.g₁ P.g₂ ≠ 0) :
    P.LeftNondegenerate := by
  intro x hx
  obtain ⟨α, rfl⟩ := P.smul_g₁_surjective hcard hg₁ x
  rw [LinearMap.map_smul₂] at hx
  rcases smul_eq_zero.mp hx with rfl | h0
  · exact zero_smul (ZMod q) P.g₁
  · exact absurd h0 hpair

/-- Exact `PMF` rerandomization hiding (subgroup form): for any ciphertext `ves` whose
adjudication equals `skS • h` and whose blinding component `ves.mu` lies in `⟨g₁⟩`, rerandomizing
`ves` with uniform `r' : ZMod q` gives the exact same distribution as fresh `createVESDist`. -/
theorem reRandDist_eq_createVESDist_of_eq_smul [NeZero q] (skS skA : ZMod q) (h : G₁)
    {ves : VES G₁} (hadj : adjudicate skA ves = skS • h)
    (hmu : ∃ r₀ : ZMod q, ves.mu = r₀ • P.g₁) :
    P.reRandDist (skA • P.g₁) ves = P.createVESDist skS (skA • P.g₁) h := by
  obtain ⟨r₀, hmu⟩ := hmu
  have hω : ves.omega = skS • h + r₀ • (skA • P.g₁) := by
    rw [eq_add_of_sub_eq hadj, hmu, smul_comm]
  have hfun : (fun r' => P.reRand (skA • P.g₁) r' ves) =
      (P.createVES skS (skA • P.g₁) h) ∘ (r₀ + ·) := by
    funext r'
    simp only [reRand, createVES, Function.comp_apply, hω, hmu, add_assoc, ← add_smul]
  rw [reRandDist, hfun, ← PMF.map_comp, PMF.uniformOfFintype_map_add_left, createVESDist]

/-- Exact `PMF` rerandomization hiding in a prime-order cyclic group: rerandomizing any valid
ciphertext `ves` produces the exact same distribution as fresh `createVESDist`. -/
theorem reRandDist_eq_createVESDist [Fact q.Prime] [Fintype G₁]
    (hcard : Fintype.card G₁ = q) (hg₁ : P.g₁ ≠ 0) (hnd : P.LeftNondegenerate)
    (skS skA : ZMod q) (h : G₁) {ves : VES G₁}
    (hver : P.verifyVES (skS • P.g₂) (skA • P.g₂) h ves) :
    P.reRandDist (skA • P.g₁) ves = P.createVESDist skS (skA • P.g₁) h :=
  P.reRandDist_eq_createVESDist_of_eq_smul skS skA h
    (P.adjudicate_eq_sign_of_verifyVES hnd hver)
    ((P.smul_g₁_surjective hcard hg₁ ves.mu).imp fun _ => Eq.symm)

private theorem createVES_injective [Fact q.Prime] (hg₁ : P.g₁ ≠ 0)
    (skS : ZMod q) (pkA₁ h : G₁) :
    Function.Injective (P.createVES skS pkA₁ h) := by
  intro r₁ r₂ heq
  exact smul_left_injective (ZMod q) hg₁ (congrArg VES.mu heq)

private theorem image_createVES_eq_validVESFinset [Fact q.Prime] [Fintype G₁] [DecidableEq G₁]
    [DecidableEq GT] (hcard : Fintype.card G₁ = q) (hg₁ : P.g₁ ≠ 0) (hnd : P.LeftNondegenerate)
    (skS skA : ZMod q) (h : G₁) :
    Finset.univ.image (P.createVES skS (skA • P.g₁) h) =
      P.validVESFinset (skS • P.g₂) (skA • P.g₂) h := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, validVESFinset, Finset.mem_filter]
  constructor
  · rintro ⟨r, rfl⟩
    exact P.verifyVES_createVES (P.adjudicatorKeyValid_of_sk skA)
  · intro hver
    obtain ⟨r, hr⟩ := P.smul_g₁_surjective hcard hg₁ v.mu
    refine ⟨r, ?_⟩
    have hadj := P.adjudicate_eq_sign_of_verifyVES hnd hver
    have hω : skS • h + r • (skA • P.g₁) = v.omega := by
      rw [eq_add_of_sub_eq hadj, ← hr, smul_comm]
    cases v
    exact congrArg₂ VES.mk hω hr

/-- In a prime-order cyclic group of order `q`, there are exactly `q` valid verifiably encrypted
signatures for any `(skS • g₂, skA • g₂, h)`. -/
theorem card_validVESFinset [Fact q.Prime] [Fintype G₁] [DecidableEq GT]
    (hcard : Fintype.card G₁ = q) (hg₁ : P.g₁ ≠ 0) (hnd : P.LeftNondegenerate)
    (skS skA : ZMod q) (h : G₁) :
    (P.validVESFinset (skS • P.g₂) (skA • P.g₂) h).card = q := by
  classical
  rw [← P.image_createVES_eq_validVESFinset hcard hg₁ hnd skS skA h,
    Finset.card_image_of_injective _ (P.createVES_injective hg₁ skS (skA • P.g₁) h),
    Finset.card_univ, ZMod.card]

/-- In a prime-order cyclic group of order `q`, `createVESDist` is the exact uniform distribution
over `validVESFinset` (assigning mass `q⁻¹` to each valid ciphertext and `0` outside). -/
theorem createVESDist_eq_uniform_valid [Fact q.Prime] [Fintype G₁] [DecidableEq GT]
    (hcard : Fintype.card G₁ = q) (hg₁ : P.g₁ ≠ 0) (hnd : P.LeftNondegenerate)
    (skS skA : ZMod q) (h : G₁) :
    P.createVESDist skS (skA • P.g₁) h =
      PMF.uniformOfFinset (P.validVESFinset (skS • P.g₂) (skA • P.g₂) h)
        (Finset.card_pos.mp (by
          rw [P.card_validVESFinset hcard hg₁ hnd skS skA h]
          exact (Fact.out : q.Prime).pos)) := by
  classical
  have himg := P.image_createVES_eq_validVESFinset hcard hg₁ hnd skS skA h
  have hinj := P.createVES_injective hg₁ skS (skA • P.g₁) h
  ext v
  rw [createVESDist, PMF.map_apply, tsum_fintype, PMF.uniformOfFinset_apply,
    P.card_validVESFinset hcard hg₁ hnd skS skA h]
  by_cases hv : v ∈ P.validVESFinset (skS • P.g₂) (skA • P.g₂) h
  · simp only [hv, ↓reduceIte]
    rw [← himg, Finset.mem_image] at hv
    obtain ⟨r, -, rfl⟩ := hv
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte, PMF.uniformOfFintype_apply, ZMod.card]
    · intro b _ hbr
      have hne : P.createVES skS (skA • P.g₁) h r ≠ P.createVES skS (skA • P.g₁) h b :=
        fun heq => hbr (hinj heq.symm)
      simp only [hne, ↓reduceIte]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  · simp only [hv, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro r _
    have hne : v ≠ P.createVES skS (skA • P.g₁) h r := fun heq => by
      apply hv
      rw [← himg, Finset.mem_image]
      exact ⟨r, Finset.mem_univ r, heq.symm⟩
    simp only [hne, ↓reduceIte]

/-- Necessity of subgroup membership: if `ves.mu` is not a scalar multiple of `g₁`, rerandomizing
`ves` cannot match `createVESDist`, since `createVES skS pkA₁ h 0` lies in the support of
`createVESDist` but not in the support of `reRandDist`. -/
theorem reRandDist_ne_createVESDist_of_not_smul [NeZero q] (skS : ZMod q) (pkA₁ h : G₁)
    {ves : VES G₁} (hnot : ∀ r : ZMod q, ves.mu ≠ r • P.g₁) :
    P.reRandDist pkA₁ ves ≠ P.createVESDist skS pkA₁ h := by
  intro heq
  have hmem : P.createVES skS pkA₁ h 0 ∈ (P.reRandDist pkA₁ ves).support := by
    rw [heq, createVESDist, PMF.mem_support_map_iff]
    exact ⟨0, PMF.mem_support_uniformOfFintype 0, rfl⟩
  rw [reRandDist, PMF.mem_support_map_iff] at hmem
  obtain ⟨r', -, hr'⟩ := hmem
  have hmu := congrArg VES.mu hr'
  simp only [reRand, createVES, zero_smul] at hmu
  exact hnot (-r') (by rw [eq_neg_of_add_eq_zero_left hmu, neg_smul])

end Distribution

end Params

end Cslib.Crypto.VerifiablyEncryptedSig
