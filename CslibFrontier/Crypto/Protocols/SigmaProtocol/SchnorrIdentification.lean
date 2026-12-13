/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Identification
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear

/-!
# Schnorr identification

Schnorr's identification scheme ([BonehShoup2023], Section 19.1) is Schnorr's Sigma protocol
with the key generator that draws `α` uniformly from `ZMod q` and publishes `u = α • g`. The
one-way game for this key generator is the discrete-logarithm experiment for `g`: the adversary
wins when it outputs some `α'` with `α' • g = u`. When `g` generates a group of prime order `q`,
this `α'` is the sampled `α`.

This module provides the typed Schnorr key generator `schnorrKeyGen` and its relation lemma
`mem_support_schnorrKeyGen`, re-exporting `Identification` and `Linear`. Generic typed
Sigma-protocol identification bounds live in
`CslibFrontier/Crypto/Protocols/SigmaProtocol/Identification.lean`
(`succProbability_directAttack_le`, `eavesdropAttack_eq_directAttack`). Over a
`PrimeOrderGroupFamily` with fair-coin key generation, the asymptotic strict-PPT direct and
eavesdropping security theorems ([BonehShoup2023], Theorems 19.1 and 19.5 under the
discrete-logarithm assumption) are `PrimeOrderGroupFamily.negligible_schnorrDirectProbGame` and
`PrimeOrderGroupFamily.negligible_schnorrEavesdropProbGame` in
`CslibFrontier/Crypto/Computational/SchnorrEavesdrop.lean`; the rewinding adversary and the
simulated-view impersonator are certified by `PrimeOrderGroupFamily.isPPTOn_rewind` and
`PrimeOrderGroupFamily.isPPT_toDirect`.

## Main definitions

* `SigmaProtocol.schnorrKeyGen`: a uniform secret `α` and the public key `α • g`.

## Main results

* `SigmaProtocol.mem_support_schnorrKeyGen`: every Schnorr key pair satisfies `key.1 • g = key.2`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.1.
* [C.-P. Schnorr, *Efficient Signature Generation by Smart Cards*][Schnorr1991]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Probability

variable {q : ℕ} [NeZero q] {G C : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Schnorr key generation ([BonehShoup2023], Section 19.1): a uniform secret `α` and the
verification key `α • g`. -/
noncomputable def schnorrKeyGen (g : G) : PMF (ZMod q × G) :=
  (PMF.uniformOfFintype (ZMod q)).map fun α => (α, α • g)

/-- Every Schnorr key pair is in Schnorr's relation. -/
theorem mem_support_schnorrKeyGen {g : G} {key : ZMod q × G}
    (h : key ∈ (schnorrKeyGen g).support) : key.1 • g = key.2 := by
  obtain ⟨α, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  rfl

end Cslib.Crypto.Protocols.SigmaProtocol
