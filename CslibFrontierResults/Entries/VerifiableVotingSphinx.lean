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
  title := "Idealized-ZK Helios homomorphic ElGamal tallying and universal verifiability"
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
    VerifiableVoting.validatedHelios_universalVerifiability_nonvacuous,
    VerifiableVoting.validElGamalTally_zmod5_both_sides
  ]
  review := .recorded
  scope := "Unified idealized-ZK algebraic Helios homomorphic ElGamal scheme (heliosScheme n g, \
    Proof := Unit, TallyProof := Unit) over an additive ZMod q-module G with injective scalar \
    multiplication c ↦ c • g, built on Cslib.Crypto.Protocols.ElGamalMixnet. Ballot-validity \
    ({0, 1}) and tally-decryption verification check the idealized zero-knowledge existence \
    relations without hardwiring sk or publishing plaintext witnesses; random-oracle Fiat-Shamir \
    NIZKs and small-range discrete-log tally extraction are out of scope. Paired with a \
    ballot-stuffing witness (Game.succProbability = 1 when verifyBallot is omitted) and ZMod 5 \
    witnesses exhibiting both valid and invalid tallies with Game.succProbability = 0 < 1."

register_result "verifiable-voting-ballot-privacy-and-receipt-freeness" where
  title := "Mix-rerandomized and DDH swapped-ballot privacy and receipt-freeness boundaries"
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
    VerifiableVoting.pedersen_receiptFreeness_advantage_zero
  ]
  corollaries := [
    VerifiableVoting.mixedHelios_ballotPrivacy_indistinguishableWithin,
    VerifiableVoting.unmixedDetHelios_equalTally_ballotPrivacy_advantage_one,
    VerifiableVoting.mixedHelios_equalTally_ballotPrivacy_nonvacuous,
    VerifiableVoting.swappedBallotPair_indistinguishable_of_indcpa,
    VerifiableVoting.swappedBallotPairGame_plaintext_advantage_one,
    VerifiableVoting.reEncryptedHelios_receipt_unbinding,
    VerifiableVoting.reEncryptedHelios_coercer_check_prob,
    VerifiableVoting.receiptFreenessGame_nonvacuous_zmod5
  ]
  review := .recorded
  scope := "Combines (1) unconditional 0-advantage BPRIV-style ballot privacy on unified \
    heliosScheme for equal-tally binary profiles cast through mixedBoardDist under surjective \
    c ↦ c • g, paired with equal-tally board-inspecting attack (advantage = 1) and ZMod 5 \
    non-vacuity (< 1) witnesses; (2) uniform strict-PPT computational two-voter swapped-ballot \
    privacy under PrimeOrderGroupFamily.DDH via certified PPT hybrid reductions to \
    Encryption.INDCPA, paired with a plaintext-encryption attack witness (advantage = 1); and \
    (3) the sharp ReceiptFreenessGame boundary showing randomness-revealing Helios fails with \
    advantage = 1 against every simulator in prime-order groups while a trapdoor-hiding Pedersen \
    ballot scheme achieves advantage = 0 < 1 with valid honest and forged receipts, and ElGamal \
    re-encryption lowers randomness-receipt acceptance probability from 1 to 1/q."

register_result "sphinx-layered-onion-routing" where
  title := "Algebraic Sphinx routing correctness and idealized uniform-key hop unlinkability"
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
    SphinxOnion.verifyHopMac_wrapHop,
    SphinxOnion.verifyHopMac_tampered_false,
    SphinxOnion.sphinx_onionUnlinkability_indistinguishableWithin,
    SphinxOnion.brokenOnion_unlinkability_advantage_one,
    SphinxOnion.honestSphinx_unlinkability_nonvacuous
  ]
  review := .recorded
  scope := "Algebraic and idealized uniform-key Sphinx onion routing over a prime-order \
    ZMod q-module G with constant-shape L-slot routing vectors, invertible group blinding in \
    (ZMod q)ˣ, per-hop MAC verification (verifyHopMac), and additive stream masks. Multi-hop \
    wrapping and peeling recover the payload and group element for every hop count k and expose \
    each hop's routing slot in order for k ≤ L. Unlinkability (Game.advantage = 0) idealizes \
    per-hop blinding scalars and stream masks as fresh uniform draws rather than computational \
    DDH/PRF key derivation."

register_result "verifiable-mixnet-cascade-anonymity" where
  title := "Exact-PMF verifiable k-server ElGamal mixnet cascade integrity and honest-node \
    shuffle anonymity"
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
    SphinxOnion.VerifiableMixnet.map_dec_run,
    SphinxOnion.VerifiableMixnet.verifyMixCascade_transcript,
    SphinxOnion.mixCascade_eq_mixStep_composeCascade,
    SphinxOnion.mixCascadeDist_eq_of_honest_node,
    SphinxOnion.mixnetUnlinkability_indistinguishableWithin_of_honest_node,
    SphinxOnion.allCorruptMixnet_unlinkability_advantage_one,
    SphinxOnion.honestMixnet_unlinkability_nonvacuous
  ]
  review := .recorded
  scope := "Exact algebraic and PMF formalization of k-server ElGamal re-encryption mix cascades \
    (VerifiableMixnet, mixCascade, mixCascadeDist) built on Cslib.Crypto.Protocols.ElGamalMixnet. \
    Proves cascade multiset preservation, collapse to a single equivalent server, per-hop \
    transcript completeness and soundness (with explicit shuffle witnesses rather than \
    zero-knowledge shuffle proofs), and exact 0-advantage unlinkability whenever at least one \
    server in the cascade is honest and scalar multiplication c ↦ c • g is surjective, paired \
    with all-corrupt (Game.advantage = 1) and 3-server ZMod 5 non-vacuity (< 1) witnesses."
