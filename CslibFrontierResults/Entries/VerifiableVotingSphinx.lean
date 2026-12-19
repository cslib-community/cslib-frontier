/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.Voting.VerifiableVoting
import CslibFrontier.Crypto.Protocols.Voting.SphinxOnion

/-!
# Collected results: End-to-End Verifiable Voting, Sphinx Onion Routing, and Mixnet Cascades
-/

open Cslib.Crypto.Protocols.Voting

register_result "helios-homomorphic-verifiable-voting" where
  title := "Helios-style additively homomorphic ElGamal tallying and universal verifiability"
  topic := "cryptography"
  sources := [
    { paper := CramerGennaroSchoenmakers1997,
      theorem := unverified,
      locator := unverified },
    { paper := Adida2008,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    VerifiableVoting.helios_tally_correct,
    VerifiableVoting.helios_universalVerifiability_sound,
    VerifiableVoting.helios_universalVerifiability_succProbability_zero
  ]
  corollaries := [
    VerifiableVoting.unvalidatedHelios_ballotStuffing_succProbability_one,
    VerifiableVoting.validatedHelios_universalVerifiability_nonvacuous
  ]
  review := .recorded
  scope := "Algebraic and exact-PMF Helios-style homomorphic ElGamal voting over an additive \
    ZMod q-module G with generator g and public key pk = sk • g, built on \
    Cslib.Crypto.Protocols.ElGamalMixnet. Ballot-validity ({0, 1}) and tally-decryption checks \
    are modeled by idealized sound algebraic witnesses rather than Fiat-Shamir NIZKs in the \
    random-oracle model, and small-range discrete-log tally extraction is out of scope. Paired \
    with a ballot-stuffing witness (Game.succProbability = 1 when {0, 1} ballot validation is \
    omitted) and a non-vacuity witness (Game.succProbability = 0 < 1 with satisfiable cheating \
    predicate)."

register_result "verifiable-voting-ballot-privacy-and-receipt-freeness" where
  title := "Ballot privacy (mix-rerandomized and DDH-based swapped-ballot) and receipt-freeness \
    boundaries for homomorphic ElGamal elections"
  topic := "cryptography"
  sources := [
    { paper := BernhardEtAl2015,
      theorem := unverified,
      locator := unverified },
    { paper := Benaloh2006,
      theorem := unverified,
      locator := unverified },
    { paper := Adida2008,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    VerifiableVoting.mixedHelios_ballotPrivacy_advantage_zero,
    VerifiableVoting.heliosTwoVoterSwap_indistinguishable_of_ddh,
    VerifiableVoting.receiptRevealingHelios_breaks_receiptFreeness,
    VerifiableVoting.reEncryptedHelios_receipt_unbinding
  ]
  corollaries := [
    VerifiableVoting.mixedHelios_ballotPrivacy_indistinguishableWithin,
    VerifiableVoting.swappedBallotPair_indistinguishable_of_indcpa,
    VerifiableVoting.reEncryptedHelios_coercer_check_prob,
    VerifiableVoting.reRandomizedTwoVoter_receiptFree_advantage_zero
  ]
  review := .recorded
  scope := "Combines (1) unconditional 0-advantage BPRIV-style ballot privacy for equal-tally \
    binary profiles cast through ElGamalMixnet.shuffleDist under surjective scalar multiplication \
    c ↦ c • g; (2) uniform strict-PPT computational two-voter swapped-ballot privacy under \
    PrimeOrderGroupFamily.DDH via certified PPT hybrid reductions to Encryption.INDCPA; and \
    (3) the sharp receipt-freeness boundary showing randomness-revealing Helios fails \
    receipt-freeness with Game.advantage = 1 against every simulator in prime-order groups while \
    re-encryption (ElGamalMixnet.reEncDist) unbinds voter randomness (Game.advantage = 0 and \
    randomness-receipt acceptance probability 1/q)."

register_result "sphinx-layered-onion-routing" where
  title := "Sphinx constant-shape layered onion routing correctness and hop unlinkability"
  topic := "cryptography"
  sources := [
    { paper := DanezisGoldberg2009,
      theorem := unverified,
      locator := unverified },
    { paper := CamenischLysyanskaya2005,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    SphinxOnion.peelRoute_wrapOnion_payload,
    SphinxOnion.peelRoute_wrapOnion_routing,
    SphinxOnion.sphinx_onionUnlinkability_advantage_zero
  ]
  corollaries := [
    SphinxOnion.peelRoute_wrapOnion_groupElem,
    SphinxOnion.sphinxHeader_slotCount_invariant,
    SphinxOnion.sphinx_onionUnlinkability_indistinguishableWithin,
    SphinxOnion.brokenOnion_unlinkability_advantage_one,
    SphinxOnion.honestSphinx_unlinkability_nonvacuous
  ]
  review := .recorded
  scope := "Algebraic and exact-PMF Sphinx onion routing over a prime-order ZMod q-module G with \
    constant L-slot routing vectors, invertible group blinding in (ZMod q)ˣ, and additive stream \
    masks. Multi-hop wrapping and peeling preserve header slot count L, recover the payload and \
    group element for every hop count k, and expose each hop's routing slot in order for k ≤ L. \
    Unlinkability (Game.advantage = 0) idealizes per-hop blinding scalars and stream masks as \
    fresh uniform draws rather than computational DDH/PRF key derivation."

register_result "verifiable-mixnet-cascade-anonymity" where
  title := "Verifiable k-server ElGamal mixnet cascade integrity and honest-node shuffle anonymity"
  topic := "cryptography"
  sources := [
    { paper := Chaum1981,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    SphinxOnion.map_dec_mixCascade,
    SphinxOnion.verifyMixCascade_preserves_multiset,
    SphinxOnion.mixnetUnlinkability_advantage_zero_of_honest_node
  ]
  corollaries := [
    SphinxOnion.mixCascade_eq_mixStep_composeCascade,
    SphinxOnion.mixCascadeDist_eq_of_honest_node,
    SphinxOnion.mixnetUnlinkability_indistinguishableWithin_of_honest_node,
    SphinxOnion.allCorruptMixnet_unlinkability_advantage_one,
    SphinxOnion.honestMixnet_unlinkability_nonvacuous
  ]
  review := .recorded
  scope := "Exact algebraic and PMF formalization of k-server ElGamal re-encryption mix cascades \
    built on Cslib.Crypto.Protocols.ElGamalMixnet. Proves cascade multiset preservation, collapse \
    to a single equivalent server, per-hop transcript soundness (with idealized shuffle witnesses \
    rather than zero-knowledge shuffle proofs), and exact 0-advantage unlinkability whenever at \
    least one server in the cascade is honest and scalar multiplication c ↦ c • g is surjective, \
    paired with all-corrupt (Game.advantage = 1) and 3-server ZMod 5 non-vacuity (< 1) witnesses."
