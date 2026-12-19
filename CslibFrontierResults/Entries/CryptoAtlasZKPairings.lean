/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.Commitment
import CslibFrontier.Crypto.Computational.KZG.Security
import CslibFrontier.Crypto.Computational.Pairing.BDN.Security
import CslibFrontier.Crypto.Computational.Pairing.BGLS.Security
import CslibFrontier.Crypto.Computational.PedersenCommitment.Concrete
import CslibFrontier.Crypto.Computational.PietrzakVDF.Scheme
import CslibFrontier.Crypto.Computational.SchnorrNIZK.PoK
import CslibFrontier.Crypto.Computational.ZeroKnowledge.Levin
import CslibFrontier.Crypto.Protocols.BCS.Basic
import CslibFrontier.Crypto.Protocols.BCS.ROM.KnowledgeSoundness
import CslibFrontier.Crypto.Protocols.BulletproofIPA
import CslibFrontier.Crypto.Protocols.FRI.DeepALI
import CslibFrontier.Crypto.Protocols.FRI.JohnsonSoundness
import CslibFrontier.Crypto.Protocols.Ligero.ComposedIOPSound
import CslibFrontier.Crypto.Protocols.NovaFolding
import CslibFrontier.Crypto.Protocols.Plonk.KZG
import CslibFrontier.Crypto.Protocols.Plookup
import CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroEvalIOP
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Asymptotic
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Composition
import CslibFrontier.Crypto.Protocols.SigmaProtocol.DualKeyEqualPlaintexts
import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky
import CslibFrontier.Crypto.Protocols.Spartan.AffineIOP
import CslibFrontier.Crypto.Protocols.TreeSpecialSound.RomExtract

/-!
# Collected results: Zero-knowledge proofs, IOPs, commitments, and pairings atlas

Result registry entries covering pairing-based multi-signatures and aggregate signatures, KZG,
Pedersen, and Naor commitments, Pietrzak VDFs, Sigma protocols and Fiat–Shamir NIZKs, PLONK,
Plookup, Nova folding, Bulletproofs IPA, BCS compilation, FRI, DEEP-ALI, Ligero, and Spartan.
-/

register_result "bdn-kosk-unweighted-bls-multisig-co-cdh" where
  title := "Word-level KOSK unweighted BLS multi-signature unforgeability from co-CDH"
  topic := "cryptography"
  sources := [
    { paper := Boldyreva2003, theorem := unverified, locator := unverified },
    { paper := BonehDrijversNeven2018, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := unverified,
      locator := "Section 15.5.1, printed pp. 627–629 (underlying BLS step)" }
  ]
  theorems := [
    Cslib.Crypto.BDN.koskWordVerify_honest,
    Cslib.Crypto.BDN.isOraclePPT_koskToBlsWord,
    Cslib.Crypto.BDN.succProbability_koskWordGame_le_bls,
    Cslib.Crypto.BDN.CoCDH.koskWordUnforgeable
  ]
  scope := "Certifies the intermediate word-level knowledge-of-secret-key (KOSK) unweighted BLS \
    multi-signature reduction to single-signer native BLS in the ROM over deterministic group \
    schedules under `PrimeOrderGroupFamily.CoCDH`. Does not cover proof-of-possession \
    registration or the plain-public-key forking theorem of Boneh–Drijvers–Neven."
  review := .recorded

register_result "bgls-aggregate-signatures-kosk-and-distinct-co-cdh" where
  title := "Word-level KOSK and distinct-message BGLS aggregate signature security from co-CDH"
  topic := "cryptography"
  sources := [
    { paper := BonehGentryLynnShacham2003, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := unverified,
      locator := "printed p. 628 (Attack Game 15.1 & Definition 15.3)" }
  ]
  theorems := [
    Cslib.Crypto.BGLS.isOraclePPT_wordKoskToSingleForger,
    Cslib.Crypto.BGLS.succProbability_wordKoskGame_le_wordEufCmaGame,
    Cslib.Crypto.BGLS.CoCDH.wordKoskEufCma_bgls,
    Cslib.Crypto.BGLS.isPPT_bglsDistinctBankedCoCDHAdversary,
    Cslib.Crypto.BGLS.succProbability_wordDistinctGame_le_coCdh_raw,
    Cslib.Crypto.BGLS.CoCDH.wordDistinctEufCma_bgls
  ]
  scope := "Certifies two intermediate word-level uniform strict oracle-PPT ROM security steps \
    for BGLS aggregate signatures under `PrimeOrderGroupFamily.CoCDH` on deterministic group \
    schedules: a generalized KOSK step over asymmetric Type-3 pairings and a distinct-message \
    step without KOSK over pairings admitting a linear homomorphism `ψ : G₁ →ₗ[ZMod q] G₀`."
  review := .recorded

register_result "kzg-evaluation-binding-from-tsdh" where
  title := "Word-level KZG single-point evaluation binding from bilateral t-SDH"
  topic := "cryptography"
  sources := [
    { paper := KateZaveruchaGoldberg2010, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.PairingGroupFamily.isPPT_evalBindingToTSDH,
    Cslib.Crypto.PairingGroupFamily.succProbability_evalBindingGame_le_tsdhGame,
    Cslib.Crypto.PairingGroupFamily.evalBindingSecure_of_tSDH
  ]
  scope := "Formalizes the library-novel bilateral asymptotic `t`-Strong Diffie–Hellman (`TSDH`) \
    assumption and single-point evaluation-binding security (`EvalBindingSecure`) for word-level \
    KZG commitments over any `PairingGroupFamily`, certifying a uniform strict-PPT reduction \
    with a `1 / 2 ^ n` fair-coin SRS sampling gap."
  review := .recorded

section
open Cslib.Crypto.PrimeOrderGroupFamily

register_result "pedersen-commitment-concrete-hiding-sharpness-and-converse-dl" where
  title := "Concrete hiding bounds, sharpness, and converse DL reduction for Pedersen commitments"
  topic := "cryptography"
  sources := [
    { paper := Pedersen1991, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := unverified, locator := unverified }
  ]
  theorems := [
    indistinguishableWithin_pedersenHidingForKey,
    indistinguishableWithin_pedersenHidingGame,
    isPPT_pedersenZeroKeyHidingAdversary,
    advantage_pedersenHidingForKey_zero_eq_one,
    inv_sub_le_advantage_pedersenHidingGame,
    isPPTOn_pedersenEquivocatorOfDL,
    succProbability_discreteLogGame_le_bindingGame_pedersenKeyDistProb_add
  ]
  scope := "Proves concrete `Game.IndistinguishableWithin` hiding bounds (`2 / 2 ^ n` for any \
    fixed `h ≠ 0`, `1 / m n + 4 / 2 ^ n` over setups of order `≥ m n`) under fair-coin sampling, \
    proves sharpness at `h = 0` (advantage `1`) and tightness of the `1 / m` term, and certifies \
    the converse word-level strict-PPT discrete-log-to-binding reduction."
  review := .recorded

end

section
open Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen

register_result "pedersen-vss-word-level-dl-binding" where
  title := "Word-level asymptotic discrete-logarithm binding reduction for Pedersen VSS"
  topic := "cryptography"
  sources := [
    { paper := Pedersen1991, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := unverified, locator := unverified }
  ]
  theorems := [
    isPPTOn_vssToDLWord,
    succProbability_bindingGame_le_discreteLogGame,
    negligible_bindingGame_of_discreteLog
  ]
  scope := "Certifies a computable uniform strict-PPT (`IsPPTOn`) reduction from word-level \
    Pedersen verifiable secret sharing equivocation (two openings of at least `t + 1` valid \
    shares reconstructing distinct secrets) to `PrimeOrderGroupFamily.DiscreteLog`."
  review := .recorded

end

register_result "naor-bit-commitment-from-owf-and-prg" where
  title := "Statistically binding, computationally hiding Naor bit commitment from OWFs and PRGs"
  topic := "cryptography"
  sources := [
    { paper := Naor1991, theorem := unverified, locator := unverified },
    { paper := HILL1999, theorem := unverified, locator := unverified },
    { paper := Goldreich2001, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.PseudorandomGenerator.naorGenerableStatefulHiding,
    Cslib.Crypto.NonuniformPRG.naorStatefulHiding,
    Cslib.Crypto.negligible_naorBindingError,
    Cslib.Crypto.OneWay.exists_generableBitCommitmentScheme,
    Cslib.Crypto.NonuniformOneWay.exists_bitCommitmentScheme
  ]
  scope := "Proves statistical binding (`negligible_naorBindingError`) and fixed-advice two-stage \
    stateful computational hiding (`StatefulHiding` / `GenerableStatefulHiding`) of Naor's bit \
    commitment scheme from length-tripling PRGs, and composes with HILL to construct bit \
    commitment schemes from uniform (for generable auxiliary inputs) and nonuniform one-way \
    functions."
  review := .recorded

register_result "pietrzak-vdf-word-level-signed-unit-completeness" where
  title := "Word-level Pietrzak VDF arithmetic, interactive, and Fiat–Shamir completeness"
  topic := "cryptography"
  sources := [
    { paper := Pietrzak2019, theorem := unverified, locator := unverified },
    { paper := BonehBunzFisch2018, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.PietrzakVDF.computableInPolyTime_wordEval,
    Cslib.Crypto.PietrzakVDF.computableInPolyTime_wordVerify,
    Cslib.Crypto.PietrzakVDF.wordVerify_wordProve,
    Cslib.Crypto.PietrzakVDF.pietrzakInteractive_complete,
    Cslib.Crypto.PietrzakVDF.isOraclePPTOn_wordFSVerify,
    Cslib.Crypto.PietrzakVDF.isOraclePPTOn_wordFSProve,
    Cslib.Crypto.PietrzakVDF.wordPietrzakFS_complete
  ]
  scope := "Instantiates Pietrzak's recursive-halving VDF at word level over the signed-unit \
    quotient `(ZMod N)ˣ ⧸ {±1}`, certifying polynomial-time evaluation, proving, and \
    verification (requiring `PolyBounded id (fun n => 2 ^ rounds n)` for evaluation and proving), \
    interactive completeness, and Fiat–Shamir ROM completeness. Operates over the full \
    signed-unit quotient rather than the Blum safe-prime quadratic-residue subgroup `QR_N^+`."
  review := .recorded

section
open Cslib.Crypto.Protocols.SigmaProtocol

register_result "sigma-protocol-and-or-parallel-composition" where
  title := "AND, OR, and k-fold parallel composition of Sigma protocols"
  topic := "cryptography"
  sources := [
    { paper := CramerDamgardSchoenmakers1994, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := unverified,
      locator := "Section 19.7 and Exercise 19.6, printed pp. 810–811" }
  ]
  theorems := [
    andProof_complete,
    andProof_specialSoundness,
    andProof_specialHVZK,
    orProof_complete,
    orProofWith_specialSoundness,
    orProof_specialHVZK,
    parallelRepetition_complete,
    parallelRepetition_specialSoundness,
    parallelRepetition_specialHVZK
  ]
  scope := "Proves exact completeness, special soundness, and exact special HVZK preservation \
    under AND composition, additive-group OR composition, and `k`-fold parallel repetition (for \
    any `k : ℕ`, including `k = 0`). Computational PPT extractor/simulator efficiency \
    preservation is handled separately in `SigmaProtocol.Efficient`."
  review := .recorded

register_result "fiat-shamir-nizk-rom-zk-and-extraction-bounds" where
  title := "Fiat–Shamir NIZK completeness, zero-knowledge, and extraction bounds in the ROM"
  topic := "cryptography"
  sources := [
    { paper := FiatShamir1986, theorem := unverified, locator := unverified },
    { paper := BellareNeven2006, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := unverified,
      locator := "Sections 20.3.3–20.3.5 (Attack Game 20.3 & bound (20.9) step)" }
  ]
  theorems := [
    fiatShamirNIZK_complete,
    advantage_fiatShamirNIZKRealGame_simGame_le,
    succProbability_fiatShamirNIZKPokGame_le,
    succProbability_fiatShamirNIZKSimExtGame_le,
    succProbability_fiatShamirNIZKRealExtGame_le
  ]
  scope := "Concrete single-instance steps toward Boneh–Shoup Theorems 20.2–20.3 in the \
    `OracleComp` random-oracle model (no PPT simulator/extractor efficiency certification and no \
    asymptotic family statement): proves exact ROM completeness and query-bounded \
    programmable-ROM bounds for zero knowledge, plain PoK extraction, simulation-extractability, \
    and witness-gated real-prover extraction with `H(y, t)` hashing."
  review := .recorded

register_result "lyubashevsky-abort-identification-and-sis-fork-extraction" where
  title := "Lyubashevsky identification with aborts, HVZK, and SIS fork extraction"
  topic := "cryptography"
  sources := [
    { paper := Lyubashevsky2009, theorem := unverified, locator := unverified },
    { paper := Lyubashevsky2012, theorem := unverified, locator := unverified },
    { paper := DucasEtAl2018, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := unverified, locator := unverified }
  ]
  theorems := [
    lyubashevsky_nonAbortComplete,
    lyubashevsky_acceptedTranscript_none_le,
    lyubashevsky_specialSoundness,
    lyubashevsky_nonAbortSpecialHVZK,
    lyubashevskyForkToSIS,
    lyubashevskySignatureForkToSIS,
    lyubashevsky_fork_success_le_sis_add
  ]
  scope := "Formalizes Lyubashevsky's lattice identification protocol with uniform-box rejection \
    sampling as a Sigma protocol with aborts: non-abort completeness, abort-probability bound, \
    relaxed-SIS special soundness, exact non-abort HVZK, homogeneous SIS fork extraction for \
    identification and Fiat–Shamir-with-aborts signatures, and a concrete public-key-only \
    fork-to-SIS bound."
  review := .recorded

register_result "dual-key-elgamal-equal-plaintexts-sigma-and-nizk" where
  title := "Chaum–Pedersen Sigma protocol and Fiat–Shamir NIZK for dual-key ElGamal equality"
  topic := "cryptography"
  sources := [
    { paper := ChaumPedersen1992, theorem := unverified, locator := unverified },
    { paper := NaorYung1990, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := unverified, locator := "Section 20.2" }
  ]
  theorems := [
    dualKeyEqualPlaintextsRel_iff,
    dualKeyEqualPlaintexts_complete,
    dualKeyEqualPlaintexts_specialSoundness,
    dualKeyEqualPlaintexts_specialHVZK,
    dualKeyEqualPlaintexts_advantage_fiatShamirNIZKRealGame_simGame_le,
    dualKeyEqualPlaintexts_fiatShamirNIZK_soundness_le
  ]
  scope := "Proves exact relation equivalence for ElGamal double encryption under two independent \
    keys, exact completeness, special soundness, and special HVZK of the linear Sigma protocol, \
    plus concrete single-instance Fiat–Shamir NIZK zero-knowledge and soundness bounds in the \
    ROM (steps toward Boneh–Shoup Theorems 20.2–20.3, with no PPT simulator/extractor \
    certification and no asymptotic family statement)."
  review := .recorded

end

register_result "tree-special-sound-1-round-rom-extractor" where
  title := "Constructive 1-round Q-query classical-ROM tree-special-soundness extractor"
  topic := "cryptography"
  sources := [
    { paper := AFK2022, theorem := unverified, locator := unverified },
    { paper := BellareNeven2006, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.TreeSpecialSound.romTreeExtract1_expected_runs_le,
    Cslib.Crypto.Protocols.TreeSpecialSound.romTreeExtract1_prob_ge,
    Cslib.Crypto.Protocols.TreeSpecialSound.romTreeExtract1_truncated_half_loss
  ]
  scope := "Proves an unconditional expected prover-execution bound `≤ 1 + Q * (k - 1)`, a \
    `Q`-query extraction probability lower bound `romNamedAcceptProb - Q * (k - 1) / |H|`, and a \
    Markov-truncated half-loss bound for the constructive 1-round classical-ROM extractor \
    `romTreeExtract1`."
  review := .recorded

section
open Cslib.Crypto.PrimeOrderGroupFamily

register_result "schnorr-nizk-rom-proof-of-knowledge-from-dl" where
  title := "Uniform oracle-PPT Schnorr NIZK proof of knowledge in the ROM from discrete log"
  topic := "cryptography"
  sources := [
    { paper := FiatShamir1986, theorem := unverified, locator := unverified },
    { paper := BellareNeven2006, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := unverified, locator := unverified }
  ]
  theorems := [
    isPPTOn_schnorrNIZKPokForkingAdversary,
    succProbability_wordNIZKPokGame_bound,
    DiscreteLog.negligible_wordNIZKPokGame
  ]
  scope := "Certifies the word-level uniform strict-PPT forking extractor for plain random-oracle \
    Schnorr NIZK proofs of knowledge over deterministic group-description families under \
    `PrimeOrderGroupFamily.DiscreteLog`. Scoped to single-channel uniform oracle-PPT provers \
    without proving queries or auxiliary input."
  review := .recorded

end

register_result "plonk-kzg-compilation-completeness-and-escape-step" where
  title := "KZG compilation of the PLONK univariate PIOP: completeness and escape step"
  topic := "cryptography"
  sources := [
    { paper := GabizonWilliamsonCiobotaru2019, theorem := unverified, locator := unverified },
    { paper := KateZaveruchaGoldberg2010, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Plonk.plonkKZG_complete,
    Cslib.Crypto.Protocols.Plonk.plonkKZGVerify_piop_or_extractTrapdoor_or_batchColl,
    Cslib.Crypto.Protocols.Plonk.plonkKZG_escape_prob_le
  ]
  scope := "Compiles the PLONK univariate PIOP with single-point KZG commitments, proving exact \
    completeness and a known-polynomial algebraic extraction and escape-probability step (either \
    the PIOP accepts, an explicit `t`-SDH trapdoor witness is extracted, or the batched opening \
    collides). Does not formalize full computational `q`-SDH knowledge soundness."
  review := .recorded

register_result "plookup-bivariate-identity-and-schwartz-zippel-soundness" where
  title := "Plookup bivariate polynomial equivalence and Schwartz–Zippel lookup soundness"
  topic := "cryptography"
  sources := [
    { paper := GabizonWilliamson2020, theorem := unverified, locator := unverified },
    { paper := Schwartz1980, theorem := unverified, locator := unverified },
    { paper := Zippel1979, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Plookup.exists_plookup_polyIdentity_of_subset,
    Cslib.Crypto.Protocols.Plookup.plookup_polyIdentity_iff,
    Cslib.Crypto.Protocols.Plookup.toOuterMeasure_plookupEval_eq_le
  ]
  scope := "Proves the standalone bivariate polynomial equivalence characterizing witness \
    inclusion in a lookup table of length `≥ 2` over any integral domain, plus the \
    information-theoretic `2 * (n + d + 1) / |F|` soundness bound on uniform `(β, γ) : F × F` for \
    a pre-fixed merged vector over a finite integral domain."
  review := .recorded

register_result "nova-relaxed-r1cs-folding-and-ivc-accumulator" where
  title := "Nova relaxed R1CS folding, 3-challenge extraction, and iterated accumulator folding"
  topic := "cryptography"
  sources := [
    { paper := KothapalliSettyTzialla2022, theorem := unverified, locator := unverified },
    { paper := Pedersen1991, theorem := unverified,
      locator := "Section 3 (vector Pedersen commitment)" },
    { paper := Valiant2008, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.NovaFolding.extractDL_of_dlRelation,
    Cslib.Crypto.Protocols.NovaFolding.vecPedersenLaw_perfectHiding,
    Cslib.Crypto.Protocols.NovaFolding.nova_fold_complete,
    Cslib.Crypto.Protocols.NovaFolding.nova_fold_threeChallenge_extract,
    Cslib.Crypto.Protocols.NovaFolding.nova_fold_interactive_soundness_le_of_gW_binding,
    Cslib.Crypto.Protocols.NovaFolding.nova_ivc_from_trivial_invariant
  ]
  scope := "Formalizes Nova folding for vector-Pedersen-committed relaxed R1CS over `ZMod q`-\
    modules: exact completeness, deterministic 3-challenge Vandermonde extraction, a `≤ 2 / q` \
    soundness step requiring perfectly `ck.gW`-binding commitments (failing in prime-order \
    hiding Pedersen groups when `n ≥ 1, h ≠ 0` or `n ≥ 2`, holding only in free `ZMod q`-modules \
    of rank `≥ n + 1`), and iterated accumulator-folding completeness over an R1CS list only (no \
    state-transition chaining `z_{i+1} = F(z_i)`, recursive verifier arithmetization, cycle of \
    curves, or IVC soundness)."
  review := .recorded

register_result "bulletproofs-ipa-algebraic-folding-and-extraction" where
  title := "Algebraic Bulletproofs inner-product argument folding completeness and extraction"
  topic := "cryptography"
  sources := [
    { paper := BunzBootleBonehPoelstraWuilleMaxwell2018, theorem := unverified,
      locator := unverified },
    { paper := BootleCerulliChaidosGrothPetit2016, theorem := unverified, locator := unverified },
    { paper := Pedersen1991, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.BulletproofIPA.ipaVerifies_ipaProve,
    Cslib.Crypto.Protocols.BulletproofIPA.ipaExtract3_spec,
    Cslib.Crypto.Protocols.BulletproofIPA.ipaExtractStep_of_foldWitness,
    Cslib.Crypto.Protocols.BulletproofIPA.foldWitness_of_ipaExtractStep_eq_witness
  ]
  scope := "Formalizes deterministic fixed-challenge completeness and single-step 4-challenge \
    algebraic folding extraction for power-of-two inner-product arguments over any field `F` and \
    `F`-module `G`. Rewinding tree generation, witness-extended emulation, Fiat–Shamir ROM \
    security, and computational discrete-log reductions are outside the module scope."
  review := .recorded

section
open Cslib.Crypto

register_result "np-relation-zero-knowledge-via-levin-reduction" where
  title := "Single-session NP-relation zero knowledge via Levin reductions to 3SAT"
  topic := "cryptography"
  sources := [
    { paper := GoldreichMicaliWigderson1991, theorem := unverified, locator := unverified },
    { paper := Goldreich1998Fragments, theorem := unverified, locator := unverified },
    { paper := Goldreich2008, theorem := unverified, locator := unverified }
  ]
  theorems := [
    ZKProof.AuxiliaryInputZeroKnowledge.withRelationWitness,
    PseudorandomGenerator.isWitness_levinSingleZKProof,
    PseudorandomGenerator.auxiliaryInputZeroKnowledge_levinSingleZKProof_of_advicePRG
  ]
  scope := "Single-session (`1 / 3`-soundness) step rather than the full GMW theorem: lifts \
    masked-3SAT single-session zero knowledge to any NP relation Levin-reducible to 3SAT while \
    preserving the relation's own witness checker, proving auxiliary-input zero knowledge under \
    the library-novel `Cslib.Crypto.GMW.AdvicePRG` premise (and uniform generable ZK under \
    uniform PRGs)."
  review := .recorded

end

register_result "bcs-transform-completeness-and-table-binding" where
  title := "BCS transform completeness, Merkle-collision dichotomy, and table binding"
  topic := "cryptography"
  sources := [
    { paper := BenSassonChiesaSpooner2016, theorem := unverified, locator := unverified },
    { paper := ChiesaYogev2024, theorem := "Construction 25.1.1 and Remark 25.1.3",
      locator := "printed pp. 274–277" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.BCS.bcsVerify_bcsProve_eq_true,
    Cslib.Crypto.Protocols.BCS.bcs_sound_or_merkleCollision,
    Cslib.Crypto.Protocols.BCS.bcs_knowledge_or_merkleCollision,
    Cslib.Crypto.Protocols.BCS.CollisionResistant.bcsTableBinding_negligible
  ]
  scope := "Formalizes the deterministic Ben-Sasson–Chiesa–Spooner compilation of multi-round \
    public-coin IOPs via Merkle commitments and Fiat–Shamir challenges: exact completeness, \
    deterministic soundness/knowledge vs. Merkle-collision dichotomies, and negligible table \
    binding from collision-resistant hash families."
  review := .recorded

register_result "bcs-transform-adaptive-straight-line-rom-knowledge-soundness" where
  title := "Adaptive straight-line ROM knowledge soundness of the BCS transform"
  topic := "cryptography"
  sources := [
    { paper := BenSassonChiesaSpooner2016, theorem := unverified, locator := unverified },
    { paper := ChiesaYogev2024, theorem := unverified,
      locator := "Chapter 26, compare Theorem 26.1.1 & Construction 26.1.3, pp. 288–291" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.BCS.bcsROMKnowledgeSoundness_bound,
    Cslib.Crypto.Protocols.BCS.bcsROMKnowledgeSoundness_bound_of_prover_verifier
  ]
  scope := "Proves explicit non-asymptotic adaptive straight-line ROM knowledge-soundness bounds \
    for the BCS transform without rewinding under the deterministic-extraction round-by-round \
    hypothesis `IOPDeterministicRoundByRoundKnowledgeSoundness` (strictly stronger than \
    Chiesa–Yogev Definition 31.1.6; not rewinding Theorem 31.3.1)."
  review := .recorded

section
open Cslib.Crypto.Protocols.FRI

register_result "smooth-fri-unconditional-unique-and-johnson-soundness" where
  title := "Unconditional unique-decoding and Johnson-bound smooth FRI IOP and BCS soundness"
  topic := "cryptography"
  sources := [
    { paper := BenSassonCarmonIshaiKoppartySaraf2020, theorem := unverified,
      locator := "accepted JACM ms., compare Lemma 8.2 & Theorem 8.3, pp. 38–43 (single-word)" },
    { paper := BenSassonBentovHoreshRiabzev2018, theorem := unverified, locator := unverified },
    { paper := BenSassonChiesaSpooner2016, theorem := unverified, locator := unverified },
    { paper := ChiesaYogev2024, theorem := unverified, locator := unverified }
  ]
  theorems := [
    friSmoothIOP_interactiveGame_le_of_unique,
    friSmoothBCS_romSoundness_bound_of_unique,
    friSmoothIOP_interactiveGame_le_of_johnson,
    friSmoothIOP_rbrSound_of_johnson,
    friSmoothBCS_romSoundness_bound_of_johnson
  ]
  scope := "Discharges curve proximity-gap hypotheses unconditionally for single-word smooth `2 ^ \
    stepLog i`-to-1 FRI IOPs in both the unique-decoding and Johnson-bound regimes, yielding \
    interactive IOP soundness, round-by-round soundness, and two-channel BCS random-oracle \
    soundness bounds. Johnson-regime bounds use this library's original explicit Siegel-\
    interpolation constants rather than JACM Lemma 8.2 / Theorem 8.3's displayed error constants."
  review := .recorded

register_result "deep-ali-coset-folding-and-out-of-domain-soundness" where
  title := "Arbitrary-arity coset-folding correlated agreement and DEEP-ALI soundness"
  topic := "cryptography"
  sources := [
    { paper := BenSassonGoldbergKoppartySaraf2020, theorem := unverified, locator := unverified },
    { paper := BenSassonCarmonIshaiKoppartySaraf2020, theorem := unverified,
      locator := unverified },
    { paper := BenSassonBentovHoreshRiabzev2018, theorem := unverified, locator := unverified }
  ]
  theorems := [
    toOuterMeasure_foldWord_reedSolomon_close_le_unique,
    toOuterMeasure_foldWord_reedSolomon_weighted_agree_le_johnson_exact,
    deepALIGame_honest_eq_pure_true,
    deepALIGame_le_of_unique,
    deepALIGame_le_of_johnson_eta
  ]
  scope := "Proves standalone single-step `a`-to-1 coset-folding correlated-agreement bounds for \
    arbitrary positive arity `a` (unique-decoding and exact weighted Johnson regimes), \
    out-of-domain DEEP quotienting, and DEEP-ALI completeness and soundness bounds in both \
    regimes. Johnson-regime bounds use this library's original explicit Siegel-interpolation \
    constants rather than JACM Lemma 8.2 / Theorem 8.3's displayed error constants."
  review := .recorded

end

register_result "composed-sumcheck-ligero-rbr-and-bcs-knowledge-soundness" where
  title := "Composed Sumcheck and Ligero RBR and BCS ROM knowledge soundness"
  topic := "cryptography"
  sources := [
    { paper := AmesHazayIshaiVenkitasubramaniam2017, theorem := unverified, locator := unverified },
    { paper := BenSassonChiesaSpooner2016, theorem := unverified, locator := unverified },
    { paper := ChiesaYogev2024, theorem := unverified, locator := unverified },
    { paper := LundFortnowKarloffNisan1992, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Ligero.composedSumcheckLigeroIOP_rbr_knowledgeSoundness,
    Cslib.Crypto.Protocols.Ligero.composedSumcheckLigeroIOP_rbr_escape_le,
    Cslib.Crypto.Protocols.Ligero.composed_sumcheck_ligero_bcs_rom_bound
  ]
  scope := "Proves deterministic round-by-round knowledge soundness, unified per-round challenge \
    escape bound `max (dSc / |F|) (max ((n / |F|) ^ rRep) ((gMax / n) ^ t))`, and adaptive \
    straight-line BCS ROM knowledge soundness for the `(μ + 3)`-round composed Sumcheck plus \
    Ligero public-coin IOP with discharged verifier Merkle query cost `(μ + 1 + t) * (d + 1)`."
  review := .recorded

section
open Cslib.Crypto.Protocols

register_result "ligero-column-oracle-eval-iop-and-bcs-knowledge-soundness" where
  title := "Prover-committed column-oracle Ligero evaluation IOP and BCS knowledge soundness"
  topic := "cryptography"
  sources := [
    { paper := AmesHazayIshaiVenkitasubramaniam2017, theorem := unverified,
      locator := "CCS 2017, Sections 4.1–4.2, printed pp. 2092–2094" },
    { paper := BenSassonCarmonIshaiKoppartySaraf2020, theorem := unverified,
      locator := unverified },
    { paper := BenSassonChiesaSpooner2016, theorem := unverified, locator := unverified },
    { paper := ChiesaYogev2024, theorem := unverified, locator := unverified }
  ]
  theorems := [
    rsLigeroEvalIOP_complete,
    rsLigeroEvalIOP_rbrKnowledgeSound,
    rsAffineLigeroEvalBCS_romKnowledgeSoundness,
    rsCurveLigeroEvalBCS_romKnowledgeSoundness,
    rsLigeroPolyEvalIOP_rbrKnowledgeSound,
    rsCurveLigeroPolyEvalBCS_romKnowledgeSoundness
  ]
  scope := "Proves exact completeness, deterministic straight-line RBR knowledge soundness, and \
    affine- and curve-batched adaptive BCS ROM knowledge soundness for prover-committed \
    column-oracle Reed–Solomon Ligero bilinear and univariate polynomial evaluation IOPs (with \
    with-replacement column sampling and unique-decoding-radius proximity gaps)."
  review := .recorded

end

register_result "spartan-spark-sparse-affine-polynomial-iop" where
  title := "Sparse affine public-input Spartan+Spark polynomial IOP knowledge soundness"
  topic := "cryptography"
  sources := [
    { paper := Setty2020, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Spartan.spartanSparkIOP_complete,
    Cslib.Crypto.Protocols.Spartan.spartanSparkIOP_rbrKnowledgeSound,
    Cslib.Crypto.Protocols.Spartan.spartanSparkIOP_knowledgeSound_le,
    Cslib.Crypto.Protocols.Spartan.spartanSparkIOP_sound_le
  ]
  scope := "Composes the 4-stage R1CS-to-Sumcheck core reduction with three Spark offline memory \
    checking IOPs and a single-query multilinear witness oracle to prove completeness, \
    straight-line RBR knowledge soundness, and concrete interactive soundness for sparse affine \
    R1CS. Formalizes the polynomial IOP layer only (not full zkSNARK/NIZK or ZK)."
  review := .recorded
