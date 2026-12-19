/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.BBGHIBE.Security
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Security
import CslibFrontier.Crypto.Computational.BonehBoyenSig.FullSecurity
import CslibFrontier.Crypto.Computational.BonehFranklinIBE.Security
import CslibFrontier.Crypto.Computational.ChaumBlindRSA.Security
import CslibFrontier.Crypto.Computational.CocksIBE.Security
import CslibFrontier.Crypto.Computational.CramerShoup.Interleaved
import CslibFrontier.Crypto.Computational.DesignatedVerifierSig.Security
import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.TwoStageSecurity
import CslibFrontier.Crypto.Computational.ElGamal.MultiUser
import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved
import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen
import CslibFrontier.Crypto.Computational.LinearEncryption.Security
import CslibFrontier.Crypto.Computational.MerkleSignature.Security
import CslibFrontier.Crypto.Computational.Paillier.Security
import CslibFrontier.Crypto.Computational.ProxySignature.Security
import CslibFrontier.Crypto.Computational.RSAAttacks
import CslibFrontier.Crypto.Computational.RSALeastSignificantBit
import CslibFrontier.Crypto.Computational.RabinFactoring
import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
import CslibFrontier.Crypto.Computational.ShamirIBS.Security
import CslibFrontier.Crypto.Computational.ThresholdRSA.Security
import CslibFrontier.Crypto.Computational.TreeSignature.Security
import CslibFrontier.Crypto.Computational.WatersSig.Security
import CslibFrontier.Crypto.Protocols.HessIBS.Security

/-!
# Collected results: Public-key cryptography atlas

Result registry entries covering public-key encryption, identity-based and hierarchical
identity-based encryption, digital signatures, blind/designated-verifier/proxy/threshold/tree
signatures, verifiable random functions, and RSA/Rabin reductions.
-/

register_result "waters-standard-model-sig-euf-cma" where
  title := "Waters standard-model signatures achieve adaptive EUF-CMA security from CDH"
  topic := "cryptography"
  sources := [
    { paper := KatzLindell2020,
      theorem := "Theorem 13.4 (CDH variant)",
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Waters.succProbability_eufCmaGame_waters_le,
    Cslib.Crypto.Waters.CDH.eufCma_watersSignatureScheme,
    Cslib.Crypto.Waters.CDH.eufCma_watersWordScheme
  ]
  review := .recorded
  scope := "Proves asymptotic adaptive EUF-CMA security (SignatureScheme.EUFCMA) of the \
    fixed-length Waters signature scheme over a symmetric DecodablePairingGroupFamily under \
    P.G₀.CDH alone (with no random oracle), and arbitrary-length WordSignatureScheme.EUFCMA via \
    HashAndSign under CDH and collision resistance. Follows Waters (EUROCRYPT 2005) §7.1–7.2's \
    CDH remark via an abort-free counting reduction rather than the decisional-BDH Theorem 2 \
    bound; primary PDF locators are unverified."

register_result "boneh-boyen-bb1-ibe-selective-security" where
  title := "Boneh–Boyen BB₁ identity-based encryption selective-ID security from Decision BDH"
  topic := "cryptography"
  sources := [
    { paper := BonehBoyen2004,
      theorem := unverified,
      locator := unverified },
    { paper := BonehShoup2023,
      theorem := "Definition 15.11 (selective-ID BB₁ reduction)",
      locator := "v0.6, Sections 15.4, 15.6.1–15.6.2, and 15.6.3.2" }
  ]
  theorems := [
    Cslib.Crypto.BonehBoyenIBE.advantage_bb1WordIBE_le_of_queryBounds,
    Cslib.Crypto.BonehBoyenIBE.ibeSelectiveOn_bb1WordIBE
  ]
  review := .recorded
  scope := "Selective-identity reduction step (IBESelectiveOn) for the word-level Boneh–Boyen \
    BB₁ IBE scheme under PairingGroupFamily.DecisionBDH against uniform strict oracle-PPT \
    selective adversaries, given a PPT group generator and a polytime G_T membership test. \
    Concrete bound advantage_bb1WordIBE_le_of_queryBounds tracks sampleExp statistical slack \
    5 / 2^n plus 2 / 2^n per key query; full adaptive-ID security is not formalized here."

register_result "full-boneh-boyen-sig-qsdh-security" where
  title := "Full Boneh–Boyen signatures achieve adaptive sEUF-CMA and EUF-CMA security under q-SDH"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Attack Game 13.1 (Full Boneh–Boyen adaptive security)",
      locator := "v0.6, Section 13.1.1" }
  ]
  theorems := [
    Cslib.Crypto.BonehBoyenSig.succProbability_fullSufCmaWordGame_le,
    Cslib.Crypto.BonehBoyenSig.QSDHHard.fullSufCma,
    Cslib.Crypto.BonehBoyenSig.QSDHHard.fullEufCma
  ]
  review := .recorded
  scope := "Proves adaptive strong (FullSUFCMA) and existential (FullEUFCMA) unforgeability for \
    word-level Full Boneh–Boyen signatures (after Boneh–Boyen EUROCRYPT 2004 / J. Cryptology \
    2008) via certified uniform strict-PPT Type-1 and Type-2 q-SDH reductions under the \
    library-novel word-level assumption QSDHHard over polynomially sized descriptor setups; \
    internal 1/q statistical losses are absorbed using a 0-SDH guesser."

register_result "boneh-franklin-basicident-selective-rom-security" where
  title := "Selective-ID ROM security of target-group Boneh–Franklin BasicIdent from Decision BDH"
  topic := "cryptography"
  sources := [
    { paper := BonehFranklin2003,
      theorem := "Theorem 4.1 (selective-ID target-group variant)",
      locator := "SIAM J. Comput. 32(3), Section 4.1" },
    { paper := BonehShoup2023,
      theorem := "Attack Games 15.7–15.8 and Definitions 15.11–15.12",
      locator := "v0.6, Section 15.6.3, printed pp. 647–652" }
  ]
  theorems := [
    Cslib.Crypto.BonehFranklinIBE.advantage_bfSelectiveROMGame_dbdhReal_le,
    Cslib.Crypto.BonehFranklinIBE.bfSelectiveROMSecure_of_decisionBDH
  ]
  review := .recorded
  scope := "Library-original selective-ID, target-group-message variant of word-level \
    Boneh–Franklin BasicIdent over any PairingGroupFamily P with polytime canonical G_T \
    membership predicate and group-parameter generator setupGen. Proves selective semantic \
    security (BFSelectiveROMSecure) in the single lazy identity random-oracle model directly \
    under PairingGroupFamily.DecisionBDH via a certified uniform strict-PPT reduction."

register_result "bbg05-hibe-selective-bdhe-security" where
  title := "Selective-ID IND-sID-CPA step for word-level BBG '05 HIBE under asymmetric BDHE"
  topic := "cryptography"
  sources := [
    { paper := BonehBoyenGoh2005,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.BBGHIBE.exists_advantage_bbgWordHIBE_le,
    Cslib.Crypto.BBGHIBE.bbgWordHIBE_selective_of_decisionBDHEHard
  ]
  review := .recorded
  scope := "Intermediate selective-ID IND-sID-CPA reduction step (BBGWordSelectiveSecure) for \
    word-level constant-size-ciphertext BBG '05 HIBE over a Type-3 PairingGroupFamily using a \
    certified uniform strict-PPT reduction to the library-novel asymmetric assumption \
    BGWBroadcastEnc.DecisionBDHEHard (distinct from BonehBoyenGoh2005's symmetric ℓ-BDHE and \
    adaptive-ID theorems)."

register_result "cocks-single-identity-pke-ind-cpa" where
  title := "Probabilistic single-identity Cocks PKE decryption-error bound and IND-CPA from QR"
  topic := "cryptography"
  sources := [
    { paper := KatzLindell2020,
      theorem := unverified,
      locator := "Section 15.4" },
    { paper := BonehShoup2023,
      theorem := "Attack Game 11.1 and Definition 11.2",
      locator := "v0.6, Section 11.2" }
  ]
  theorems := [
    Cslib.Crypto.CocksIBE.toOuterMeasure_decrypt_encrypt_keyGen_ne_le,
    Cslib.Crypto.CocksIBE.advantage_game_le_qr,
    Cslib.Crypto.CocksIBE.indcpa_cocksPKE,
    Cslib.Crypto.CocksIBE.wordINDCPA_cocksPKE
  ]
  review := .recorded
  scope := "Single-identity public-key encryption step toward Clifford Cocks' (2001) \
    quadratic-residuosity IBE scheme over Blum modulus generators gen. Proves deterministic \
    polytime Blum-root extraction, negligible CRT-boundary decryption error, concrete QR \
    reduction advantage_game_le_qr, and uniform strict-PPT single-bit (INDCPA) and multi-bit \
    (WordINDCPA) security under QuadraticResiduosityHard."

register_result "chaum-blind-rsa-one-more-unforgeability" where
  title := "One-more unforgeability of full-domain-hash Chaum blind RSA from chosen-target OMRSA"
  topic := "cryptography"
  sources := [
    { paper := PointchevalStern2000,
      theorem := unverified,
      locator := unverified },
    { paper := BonehShoup2023,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.ChaumBlindRSA.succProbability_omufGame_le,
    Cslib.Crypto.ChaumBlindRSA.OMRSAHard.omufSecure
  ]
  review := .recorded
  scope := "Proves asymptotic one-more unforgeability (OMUFSecure) of full-domain-hash Chaum \
    blind RSA over (ZMod N)ˣ in the random-oracle model against uniform strict oracle-PPT \
    adversaries, via a zero-loss certified oracle-PPT reduction omufToOMRSA to chosen-target \
    one-more RSA inversion (OMRSAHard, following Bellare–Namprempre–Pointcheval–Semanko 2001/2003)."

section
open Cslib.Crypto.PrimeOrderGroupFamily

register_result "designated-verifier-sig-rom-euf-cma" where
  title := "Computational ROM EUF-CMA security of designated-verifier signatures under discrete log"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 19.7 and Lemma 19.8",
      locator := "v0.6, Sections 19.2.2 and 19.6.1" },
    { paper := BellareNeven2006,
      theorem := "Lemma 1",
      locator := unverified },
    { paper := CramerDamgardSchoenmakers1994,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    eufCma_dvsNative_pointwise_le,
    DiscreteLog.eufCma_dvsNativeROMScheme,
    advantage_dvsROMSign_simSign_le
  ]
  review := .recorded
  scope := "Proves adaptive ROM EUF-CMA unforgeability (ROMSignature.EUFCMA) and non-transferable \
    designated-verifier signing simulation (advantage_dvsROMSign_simSign_le) for the native \
    word-level Fiat–Shamir Schnorr OR-proof DVS scheme over a deterministic group-description \
    schedule under PrimeOrderGroupFamily.DiscreteLog alone via a certified Bellare–Neven \
    forking reduction."

end

register_result "dodis-yampolskiy-vrf-two-stage-security" where
  title := "Two-stage selective and adaptive security for randomized-base Dodis–Yampolskiy VRF"
  topic := "cryptography"
  sources := [
    { paper := DodisYampolskiy2005,
      theorem := "Definition 1 and Theorem 2 (randomized-base variant)",
      locator := "Section 4.2, pp. 416–431" }
  ]
  theorems := [
    Cslib.Crypto.DodisYampolskiyVRF.dyWordSelective_advantage_le,
    Cslib.Crypto.DodisYampolskiyVRF.dyWordAdaptive_advantage_le,
    Cslib.Crypto.PairingGroupFamily.QDBDHI.dyWordSelectiveSecure,
    Cslib.Crypto.PairingGroupFamily.QDBDHI.dyWordAdaptiveSecure
  ]
  review := .recorded
  scope := "Original word-level two-stage selective and adaptive pseudorandomness theorems \
    inspired by Dodis–Yampolskiy (2005), allowing evaluation-oracle queries both before and after \
    the challenge output on {0, ..., B n - 1}. Uses certified uniform strict-PPT reductions to \
    the library-novel zero-inclusive asymmetric q-DBDHI assumption (QDBDHI); differs from \
    DodisYampolskiy2005 by sampling a fresh random nonzero base δ • g₀ in pk."

register_result "shamir-rsa-ibs-adaptive-euf-id-cma" where
  title := "Adaptive EUF-ID-CMA ROM security of RSA Shamir identity-based signatures"
  topic := "cryptography"
  sources := [
    { paper := PointchevalStern2000,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.ShamirIBS.succProbability_shamirIBSEufIdCma_le,
    Cslib.Crypto.RSAUnitOneWay.shamirIBSEufIdCma,
    Cslib.Crypto.RSAOneWay.shamirIBSEufIdCma
  ]
  review := .recorded
  scope := "Proves adaptive chosen-identity chosen-message unforgeability (ShamirIBS.EUFIDCMA) \
    in the random-oracle model (with adaptive hashId, hashMsg, extract, and sign oracles) for \
    word-level RSA Shamir IBS under RSAUnitOneWay and RSAOneWay via a certified uniform \
    strict-PPT forking reduction shamirToRSAInverter."

register_result "hess-asymmetric-ibs-cocdh-security" where
  title := "Adaptive EUF-ID-CMA ROM security of identity-bound asymmetric Hess IBS under co-CDH"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Attack Game 15.1 and Definition 15.3 (co-CDH assumption)",
      locator := "v0.6, printed p. 628" },
    { paper := BellareNeven2006,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.HessIBS.succProbability_hessIBSEufIdCmaGame_le_bls,
    Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.hessIBSEufIdCma
  ]
  review := .recorded
  scope := "Intermediate identity-bound asymmetric variant structured after Hess (SAC 2002) and \
    Bellare–Namprempre–Neven (2009), distinct from Hess Scheme 1 by binding (id, msg, r) in the \
    Fiat–Shamir hash H₂. Proves adaptive EUF-ID-CMA ROM unforgeability under \
    PrimeOrderGroupFamily.CoCDH via a certified uniform oracle-PPT reduction to BLS signatures."

section
open Cslib.Crypto.PrimeOrderGroupFamily

register_result "schnorr-signature-rom-euf-cma" where
  title := "Schnorr signatures achieve adaptive EUF-CMA security under discrete log in the ROM"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 19.7 and Lemma 19.8",
      locator := "v0.6, Section 19.2.2" },
    { paper := PointchevalStern2000,
      theorem := unverified,
      locator := unverified },
    { paper := BellareNeven2006,
      theorem := "Lemma 1",
      locator := unverified }
  ]
  theorems := [
    succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le,
    DiscreteLog.eufCma_schnorrNativeROMScheme
  ]
  review := .recorded
  scope := "Proves adaptive EUF-CMA security (ROMSignature.EUFCMA) of the native word-level \
    Schnorr signature scheme (using actual key generation and sampleExp nonces) against uniform \
    strict oracle-PPT forgers in the random-oracle model under PrimeOrderGroupFamily.DiscreteLog \
    for deterministic polynomial-length group descriptions and challenge width w with 2^w ≤ q \
    and negligible 2^(-w), via the certified PPT reduction schnorrForkingAdversary."

end

register_result "proxy-signature-warrant-rom-euf-cma" where
  title := "Warrant-based Schnorr proxy signature EUF-CMA security under discrete log in the ROM"
  topic := "cryptography"
  sources := [
    { paper := Schnorr1991,
      theorem := unverified,
      locator := unverified },
    { paper := PointchevalStern2000,
      theorem := unverified,
      locator := unverified },
    { paper := BellareNeven2006,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_wordProxyWarrantEufCmaGame_le,
    Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.warrantEufCma_proxyNativeROMScheme
  ]
  review := .recorded
  scope := "Proves single-honest-proxy malicious-proxy warrant EUF-CMA security in the random-\
    oracle model for the word-level Kim–Park–Won (ICICS 1997) Schnorr proxy signature scheme \
    under PrimeOrderGroupFamily.DiscreteLog for deterministic group descriptions via a certified \
    uniform strict-PPT two-case forking reduction partitioning query orders on H_w and H_m."

register_result "tree-signature-stateless-binary-euf-cma" where
  title := "Stateless binary tree signatures from indexed signatures and PRFs"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 14.6 (binary q = 2 PRF step)",
      locator := "v0.6, Section 14.6.3, printed p. 600" },
    { paper := Rompel1990,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.TreeSignature.succProbability_eufCmaGame_scheme_le,
    Cslib.Crypto.TreeSignature.eufCMA_scheme_of_prf,
    Cslib.Crypto.IndexedSignatureScheme.IndexedEUFCMA.exists_eufCMA_of_oneWay,
    Cslib.Crypto.OneWay.exists_eufCMA_of_hashFamily
  ]
  review := .recorded
  scope := "Binary (q = 2) step toward Boneh–Shoup Theorem 14.6: turns any indexed EUF-CMA \
    signature scheme of capacity ≥ 2 and a length-preserving PseudorandomFunction into a \
    stateless EUF-CMA signature scheme on n-bit messages for polytime depth with negligible \
    2^(-depth n), also deriving stateless EUF-CMA signatures from a one-way function and CRHF. \
    Uses a stronger length-preserving PRF premise for node coins rather than general q-ary trees."

register_result "merkle-signature-indexed-euf-cma" where
  title := "Merkle hash-based indexed signatures from one-time signatures and CRHFs"
  topic := "cryptography"
  sources := [
    { paper := Merkle1989,
      theorem := unverified,
      locator := "Section 6" },
    { paper := BonehShoup2023,
      theorem := unverified,
      locator := "v0.6, Sections 8.9, 13.2, and 14.6.1" }
  ]
  theorems := [
    Cslib.Crypto.MerkleSignature.succProbability_indexedEufCmaGame_le,
    Cslib.Crypto.SignatureScheme.OneTimeEUFCMA.indexedEUFCMA_merkle,
    Cslib.Crypto.OneWay.exists_indexedEUFCMA,
    Cslib.Crypto.OneWay.exists_counterEUFCMA
  ]
  review := .recorded
  scope := "Proves the exact concrete loss bound Pr[A forges] ≤ 2^(depth n) * Pr[oneTimeForger] \
    + Pr[collisionFinder] via certified uniform PPT collision-extraction and leaf-guessing \
    reductions, yielding IndexedEUFCMA from any OneTimeEUFCMA scheme and CRHF, and yielding \
    indexed and counter-based EUF-CMA signatures from a one-way function and CRHF."

register_result "paillier-pke-dcr-ind-cpa" where
  title := "Paillier public-key encryption is IND-CPA secure under decisional composite residuosity"
  topic := "cryptography"
  sources := [
    { paper := KatzLindell2020,
      theorem := "Theorem 15.13",
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Paillier.advantage_gameOn_le_dcr_of_closeTo,
    Cslib.Crypto.Paillier.DCR.indcpaOn_paillier
  ]
  review := .recorded
  scope := "Proves Encryption.INDCPAOn for Paillier.keyGen and Paillier.encrypt against uniform \
    strict-PPT adversaries under the decisional composite residuosity assumption DCR relative to \
    a modulus generator, via a certified strict-PPT distinguisher dcrDistinguisher with concrete \
    sampling-distance bound advantage_gameOn_le_dcr_of_closeTo. Textbook page locator unverified."

register_result "goldwasser-micali-textbook-qr-ind-cpa" where
  title := "Textbook Goldwasser–Micali QNR key generation and IND-CPA security under QR"
  topic := "cryptography"
  sources := [
    { paper := KatzLindell2020,
      theorem := "Construction 15.28 and Theorem 15.29",
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.GoldwasserMicali.advantage_textbookGame_le_qr,
    Cslib.Crypto.GoldwasserMicali.indcpa_textbookGoldwasserMicali,
    Cslib.Crypto.GoldwasserMicali.wordINDCPA_textbookGoldwasserMicali
  ]
  review := .recorded
  scope := "Formalizes strict-PPT textbook Goldwasser–Micali key generation (via per-prime Euler \
    rejection sampling over general distinct odd primes p ≠ q, parameterized by a modulus \
    generator gen) and proves single-bit INDCPA and bitwise multi-bit WordINDCPA security from \
    QuadraticResiduosityHard alone, with concrete bound advantage_textbookGame_le_qr. Page \
    locators unverified."

register_result "rabin-inversion-factoring-equivalence" where
  title := "Polynomial-time equivalence of Rabin squaring inversion and Blum-modulus factoring"
  topic := "cryptography"
  sources := [
    { paper := HofheinzKiltzShoup2013,
      theorem := "Definition 3",
      locator := "Author full version, Sections 2.1, 3.1, and 6, pp. 3–4 and 10–11" },
    { paper := GoldwasserBellare2008,
      theorem := "Definition 2.12",
      locator := "Section 2.2.4, p. 20" },
    { paper := BonehShoup2023,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.rabinOneWay_of_factoringHard,
    Cslib.Crypto.factoringHard_of_rabinOneWay,
    Cslib.Crypto.rabinOneWay_iff_factoringHard,
    Cslib.Crypto.QuadraticResiduosityHard.factoringHard
  ]
  review := .recorded
  scope := "For any Blum modulus generator gen : BlumGen (N = p * q with distinct primes \
    p ≡ q ≡ 3 mod 4), constructs certified uniform strict-PPT reductions between Rabin squaring \
    inversion (x ↦ x^2 % N) and integer factoring, proving RabinOneWay gen ↔ FactoringHard gen \
    and deriving FactoringHard from QuadraticResiduosityHard."

register_result "cramer-shoup-interleaved-cca2-security" where
  title := "Multiplicative Cramer–Shoup achieves interleaved multi-challenge CCA security under DDH"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorems 12.1 and 12.9, Exercise 12.27",
      locator := "v0.6, Sections 12.1 and 12.5, printed pp. 467–469, 489–493, and 521–522" }
  ]
  theorems := [
    Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcca2InterleavedOn_cramerShoup
  ]
  review := .recorded
  scope := "Composes single-challenge 1CCA security of multiplicative Cramer–Shoup (with hash \
    key sampled at key generation) with the generic single-to-interleaved hybrid reduction \
    INDCCA2On.indcca2InterleavedOn to establish Encryption.INDCCA2InterleavedOn under DDH and \
    collision resistance of the keyed hash on well-formed inputs."

register_result "elgamal-multi-user-adaptive-ind-cpa" where
  title := "Tight adaptive multi-user, multi-challenge ElGamal IND-CPA security under DDH"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Exercises 10.8, 10.9, 10.11, 11.5(a), and 11.11",
      locator := "v0.6, Sections 10.11 and 11.5, printed pp. 425–426, 459, and 461–462" },
    { paper := BellareBoldyrevaMicali2000,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_multiUserAdaptiveProbGame_le_ddh,
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserAdaptiveProb_indcpa,
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserAdaptiveUncappedProb_indcpa
  ]
  review := .recorded
  scope := "Over any DecodablePrimeOrderGroupFamily, proves factor-1 tight reductions (factor 2 \
    on two-world left-vs-right Game.advantage, with zero users * challenges hybrid loss) from \
    adaptive left-or-right oracle multi-user multi-challenge IND-CPA security of multiplicative \
    group-element ElGamal (both capped and uncapped query variants) directly to single-instance \
    DDH via Multi-DDH random self-reduction."

register_result "bbs-linear-encryption-dlin-ind-cpa" where
  title := "Boneh–Boyen–Shacham Linear Encryption achieves IND-CPA security under DLIN"
  topic := "cryptography"
  sources := [
    { paper := BonehBoyenShacham2004,
      theorem := unverified,
      locator := "Authors' copy, Section 3.2.1, p. 4" }
  ]
  theorems := [
    Cslib.Crypto.LinearEncryption.advantage_cpa_dlin_le,
    Cslib.Crypto.LinearEncryption.DLIN.indcpaOn_linearEncryptGroupProb,
    Cslib.Crypto.LinearEncryption.DLIN.indcpa_linearBitEncryptProb,
    Cslib.Crypto.LinearEncryption.DLIN.wordINDCPA_linearWordEncryptProb,
    Cslib.Crypto.LinearEncryption.DLIN.wordINDCPAOracle_linearWordEncryptProb
  ]
  review := .recorded
  scope := "Proves concrete and asymptotic chosen-plaintext security (group-element INDCPAOn, \
    single-bit INDCPA, multi-bit WordINDCPA, and oracle WordINDCPAOracle) for Boneh–Boyen–Shacham \
    Linear Encryption over a deterministic PrimeOrderGroupFamily under Decision Linear (DLIN) via \
    a certified 1-call uniform strict-PPT reduction cpaToDLINDistinguisher."

register_result "shoup-threshold-rsa-static-euf-cma-step" where
  title := "Static-corruption unverified-share core EUF-CMA step for Shoup's 2Δ-scaled threshold \
    RSA"
  topic := "cryptography"
  sources := [
    { paper := Shoup2000Threshold,
      theorem := "Theorem 1 (static-corruption unverified-share core step)",
      locator := "Sections 4.1–4.2" }
  ]
  theorems := [
    Cslib.Crypto.ThresholdRSA.succProbability_staticUnverifiedThreshRSAEufCmaGame_le,
    Cslib.Crypto.ThresholdRSA.RSAUnitOneWay.staticUnverifiedThreshRSA_eufCma,
    Cslib.Crypto.ThresholdRSA.RSAOneWay.staticUnverifiedThreshRSA_eufCma
  ]
  review := .recorded
  scope := "Restricted static-corruption, unverified-share, per-message-freshness core EUF-CMA \
    step (not full Shoup 2000 Theorem 1) for word-level 2Δ-scaled threshold RSA over safe-prime \
    RSA modulus generators in the random-oracle model under RSAUnitOneWay and RSAOneWay via a \
    certified strict-PPT reduction. Omits verification keys VK_i and Chaum–Pedersen share proofs."

register_result "interleaved-multi-challenge-cca-equivalence" where
  title := "Equivalence of single-challenge 1CCA and interleaved multi-challenge CCA security"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 12.1 (Attack Game 12.1 and Definitions 12.1–12.2)",
      locator := "v0.6, Section 12.1, printed pp. 467–469" },
    { paper := KatzLindell2020,
      theorem := unverified,
      locator := "3rd ed., Section 12.2" }
  ]
  theorems := [
    Cslib.Crypto.Encryption.INDCCA2On.indcca2InterleavedOn,
    Cslib.Crypto.Encryption.indcca2InterleavedOn_iff_indcca2On,
    Cslib.Crypto.Encryption.INDCCA2.indcca2Interleaved,
    Cslib.Crypto.Encryption.WordINDCCA2.wordINDCCA2Interleaved
  ]
  review := .recorded
  scope := "Proves that single-challenge adaptive chosen-ciphertext security (INDCCA2On, INDCCA2, \
    WordINDCCA2) is equivalent to fully adaptive interleaved-query multi-challenge CCA security \
    (INDCCA2InterleavedOn) against uniform strict oracle-PPT adversaries, via a certified hybrid \
    reduction interleavedToSingle with dyadic round-index sampling."

register_result "rsa-least-significant-bit-exact-inversion" where
  title := "Exact RSA inversion from a perfect least-significant-bit predictor"
  topic := "cryptography"
  sources := [
    { paper := GoldwasserBellare2008,
      theorem := "Theorem 2.56 and Corollary 2.57 (exact perfect-predictor step)",
      locator := "Sections 2.3.2, 2.4.1, and 2.4.3, pp. 27, 34, and 36" },
    { paper := BonehShoup2023,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.eval_lsbInverter,
    Cslib.Crypto.succProbability_rsaInversionGame_lsbInverter,
    Cslib.Crypto.RSAOneWay.not_frequently_alwaysCorrect_lsbPredictor
  ]
  review := .recorded
  scope := "For any odd RSA modulus N, querying a perfect RSA least-significant-bit predictor on \
    the N.size doubling inputs 2^(k*e) * y % N determines the exact binary digits of x / N and \
    recovers x with probability 1 via a certified uniform strict-PPT inverter lsbInverter, ruling \
    out frequently always-correct PPT LSB predictors under RSAOneWay. Covers exact always-correct \
    predictors rather than noisy Alexi–Chor–Goldreich–Schnorr predictors."

register_result "rsa-plain-attacks-and-factoring-hierarchy" where
  title := "Equivalence of totient and factoring hardness, and the RSA-to-factoring hierarchy"
  topic := "cryptography"
  sources := [
    { paper := AroraBarak07,
      theorem := "Lemma 20.24",
      locator := unverified },
    { paper := KatzLindell2020,
      theorem := "Theorem 9.49 and Construction 12.26",
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.gcd_sub_one_proper_of_sq_modEq_one,
    Cslib.Crypto.rsaInvert_rsaEval_mul,
    Cslib.Crypto.commonRoot_rsaEval,
    Cslib.Crypto.eq_of_pow_eq_chineseRemainderOfList_rsaEval,
    Cslib.Crypto.totientHard_iff_modulusFactoringHard,
    Cslib.Crypto.RSAOneWay.rsaKeyRecoveryHard,
    Cslib.Crypto.RSAKeyRecoveryHard.modulusFactoringHard,
    Cslib.Crypto.RSAOneWay.modulusFactoringHard
  ]
  review := .recorded
  scope := "Proves the nontrivial-square-root factoring step, plain-RSA algebraic malleability, \
    common-modulus, and Håstad broadcast attacks, the polytime equivalence TotientHard gen ↔ \
    ModulusFactoringHard from (N, φ(N)), and the strict-PPT hierarchy RSAOneWay ⇒ \
    RSAKeyRecoveryHard ⇒ ModulusFactoringHard. RSAKeyRecoveryHard is novel to this library, and \
    the converse direction (ModulusFactoringHard ⇒ RSAKeyRecoveryHard, Katz–Lindell Theorem 9.50 \
    / Corollary 9.51) is not formalized here. Textbook page locators are unverified."
