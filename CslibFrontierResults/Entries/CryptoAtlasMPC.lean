/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.BellareMicaliOT.Concrete
import CslibFrontier.Crypto.Computational.ChouOrlandiOT.Security
import CslibFrontier.Crypto.Primitives.Garbling.Arithmetic.BitComposition
import CslibFrontier.Crypto.Primitives.Garbling.FreeXOR
import CslibFrontier.Crypto.Protocols.CircuitPSI.Hybrid
import CslibFrontier.Crypto.Protocols.FNPPSI.Security
import CslibFrontier.Crypto.Protocols.MPC.BGW
import CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring
import CslibFrontier.Crypto.Protocols.MPC.Composition
import CslibFrontier.Crypto.Protocols.MPC.IKNP
import CslibFrontier.Crypto.Protocols.MPC.PSM
import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.BatchVerify
import CslibFrontier.Crypto.Protocols.MPC.SPDZ
import CslibFrontier.Crypto.Protocols.MPC.SPDZ2k
import CslibFrontier.Crypto.Protocols.MPC.Yao.Family
import CslibFrontier.Crypto.Protocols.OPPRF.OKVS
import CslibFrontier.Crypto.Protocols.OPRF.Security
import CslibFrontier.Crypto.Protocols.ORAM.PathORAM
import CslibFrontier.Crypto.Protocols.OT.BaseOTFromKEM
import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Basic
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Robust
import CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA
import CslibFrontier.Crypto.Protocols.VOLE.Basic
import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck

/-!
# Collected results: Multi-party computation, OT, garbling, secret sharing, and VOLE atlas

Result registry entries covering semi-honest and active MPC protocols (composition, BGW, SPDZ,
SPDℤ₂ₖ, Beaver squaring, replicated 3PC, Yao, PSM), oblivious transfer and OT extension, circuit
garbling, Shamir secret sharing, VOLE/QuickSilver, PSI, PIR, ORAM, OPRF/OPPRF, and two-party ECDSA.
-/

section
open Cslib.Crypto.Protocols.MPC

register_result "mpc-semi-honest-composition-and-ot14-completeness" where
  title := "Multi-party semi-honest composition, randomized wrapper, and OT₁⁴ completeness"
  topic := "cryptography"
  sources := [
    { paper := Goldreich2004,
      theorem := "Theorems 7.3.3 and 7.5.7 (perfect semi-honest composition)",
      locator := "Sections 7.3.1 & 7.5.2.1, printed pp. 636–638 & 701–703" }
  ]
  theorems := [
    PerfectSemiHonestPrivate.compose,
    PerfectSemiHonestPrivateProper.compose,
    perfectSemiHonestPrivate_randomizedWrapper,
    perfectSemiHonestPrivate_gmwOT14,
    perfectSemiHonestPrivateProper_gmwOT14Randomized
  ]
  scope := "Proves `k`-ary subprotocol composition for `m`-party perfectly semi-honest private \
    protocols over exact `PMF` equality with unrestricted `ProbComp` simulators (no PPT \
    simulator certification), reduces randomized functionalities to deterministic ones via \
    shared coin tossing, and reduces arbitrary `m`-party Boolean circuits to ideal 1-out-of-4 \
    OT for proper static coalitions `I ≠ Finset.univ` (`PerfectSemiHonestPrivateProper`, \
    narrower than Goldreich Def. 7.5.1 / Thm. 7.5.12)."
  review := .recorded

register_result "bgw-semi-honest-arithmetic-gates-and-degree-reduction" where
  title := "BGW semi-honest arithmetic multiplication and GRR degree-reduction protocol"
  topic := "cryptography"
  sources := [
    { paper := BenOrGoldwasserWigderson1988, theorem := unverified, locator := unverified },
    { paper := GennaroRabinRabin1998, theorem := unverified, locator := unverified },
    { paper := AsharovLindell2017,
      theorem := "Protocols 4.5 & 4.7 and GRR simplification",
      locator := "ePrint 2011/136, Sections 4.3 and 6.1" }
  ]
  theorems := [
    BGW.reconstruct_bgwMulStep_eq_mul,
    BGW.reconstruct_bgwDegreeReduceShare_mul_eq_mul,
    BGW.reconstruct_output_bgwDegreeReductionProtocol_eq_mul,
    BGW.perfectSemiHonestPrivateLe_bgwSum
  ]
  scope := "Formalizes BGW multiplication and Gennaro–Rabin–Rabin one-step degree reduction over \
    finite fields when `2 * t < |Party|`, proving exact secret reconstruction for both the \
    two-step and GRR protocols and perfect `t`-privacy (`|I| ≤ t`) for the BGW addition-gate \
    sum protocol only."
  review := .recorded

register_result "spdz-authenticated-shares-and-batch-maccheck" where
  title := "SPDZ authenticated secret sharing, online operations, and batch MACCheck soundness"
  topic := "cryptography"
  sources := [
    { paper := DamgardPastroSmartZakarias2012, theorem := unverified,
      locator := "ePrint 2011/535 (rev. 2012-11-05), Section 2 & Figure 1 (ZMod p)" },
    { paper := DamgardKellerLarraiaPastroSchollSmart2013, theorem := unverified,
      locator := "ePrint 2012/642 (rev. 2013-08-20), Appendix D.1, Figure 10" }
  ]
  theorems := [
    SPDZ.AuthShare.Valid.add,
    SPDZ.AuthShare.Valid.mulOnline,
    SPDZ.AuthShare.secret_mulOnline_eq_mul,
    SPDZ.eval_snd_macCheckProtocol_eq_pure_true,
    SPDZ.probability_macCheckSoundnessGame_le,
    SPDZ.eval_macCheckSoundnessAdvGame_le
  ]
  scope := "Formalizes SPDZ authenticated secret sharing over prime fields `ZMod p` (rather than \
    extension fields `F_{p^k}`), validity preservation under linear and Beaver-triple online \
    operations, commit-then-open batch `MACCheck` completeness, and the `2 / p` standalone \
    cheating-equation soundness bound."
  review := .recorded

register_result "spdz2k-authenticated-shares-and-ring-maccheck" where
  title := "SPDℤ₂ₖ authenticated share operations and s-bit ring MACCheck soundness step"
  topic := "cryptography"
  sources := [
    { paper := CramerDamgardEscuderoSchollXing2018, theorem := unverified, locator := unverified },
    { paper := DamgardPastroSmartZakarias2012, theorem := unverified, locator := unverified },
    { paper := DamgardKellerLarraiaPastroSchollSmart2013, theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    SPDZ2k.AuthShare.plaintext_mulOnline_eq_mul,
    SPDZ2k.probability_ringSingleOpeningGame_le,
    SPDZ2k.probability_ringMacCheckSoundnessGame_le,
    SPDZ2k.eval_ringMacCheckSoundnessAdvGame_le,
    SPDZ2k.eval_ringMacCheck_of_authentic_le
  ]
  scope := "Lifts SPDZ authenticated shares over `ZMod (2 ^ (k + s))` and proves standalone \
    cheating-equation soundness bounds for single opening and `s`-bit batch MAC checking with a \
    uniform `s`-bit honest MAC key. Formalizes the algebraic authentication layer rather than a \
    full UC protocol theorem."
  review := .recorded

register_result "beaver-squaring-triples-spdz-lifting-and-randbits" where
  title := "Beaver squaring triples, one-opening online squaring, and odd-prime random bits"
  topic := "cryptography"
  sources := [
    { paper := Beaver1991, theorem := unverified, locator := unverified },
    { paper := DamgardPastroSmartZakarias2012, theorem := unverified, locator := unverified },
    { paper := DamgardKellerLarraiaPastroSchollSmart2013, theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    BeaverSquaring.sum_beaverSquareShare_eq_sq,
    BeaverSquaring.perfectSemiHonestPrivateProper_beaverSquare,
    BeaverSquaring.secret_authSquareOnline_eq_sq,
    BeaverSquaring.probability_squareSacrificePairGame_le,
    BeaverSquaring.eval_randBitOfSquare_uniform
  ]
  scope := "Formalizes Beaver squaring pairs `(r, r²)` over `ZMod p`: one-opening online squaring \
    correctness and perfect semi-honest privacy for proper coalitions (`I ≠ Finset.univ`) in the \
    ideal-preprocessing hybrid model, SPDZ authenticated squaring and sacrifice soundness, and \
    uniform random-bit generation from random nonzero squares (`r ≠ 0`) over odd prime fields \
    `ZMod q` (omitting the `r = 0` abort/restart step)."
  review := .recorded

register_result "replicated-3pc-active-opening-and-batch-mul-verify" where
  title := "Active 2-out-of-3 replicated secret-sharing opening and batched multiplication verify"
  topic := "cryptography"
  sources := [
    { paper := FurukawaLindellNofWeinstein2017, theorem := unverified, locator := unverified },
    { paper := ArakiBarakFurukawaLichterLindellNofOharaWatzmanWeinstein2017,
      theorem := unverified, locator := unverified },
    { paper := ChidaGenkinHamadaIkarashiKikuchiLindellNof2018,
      theorem := unverified, locator := unverified }
  ]
  theorems := [
    Replicated3PC.rss3OpenVerifyActive_sound,
    Replicated3PC.rss3OpenVerifyActive_detect,
    Replicated3PC.mulErr_rss3MulActive,
    Replicated3PC.dotErr_rss3DotProdActive,
    Replicated3PC.batchMulVerify_complete,
    Replicated3PC.batchMulVerifyActive_sound_le,
    Replicated3PC.batchMulVerify_private
  ]
  scope := "Formalizes active-security primitives for 3-party 2-out-of-3 replicated secret \
    sharing: deterministic aborting share-opening detection against any single actively corrupted \
    party, exact additive-error extraction for 1-round multiplication and dot products, and \
    post-execution batched multiplication verification completeness, soundness, and privacy."
  review := .recorded

register_result "yao-ot-hybrid-protocol-families-and-garbler-security" where
  title := "Yao two-party protocol families in the ideal OT-hybrid model"
  topic := "cryptography"
  sources := [
    { paper := Yao1986, theorem := unverified, locator := unverified },
    { paper := LindellPinkas2009, theorem := "Protocol 2 (ideal-OT hybrid model)",
      locator := "ePrint 2004/175, Section 4.2, printed p. 15" },
    { paper := BellareHoangRogaway2012, theorem := "Figure 16 (ideal-OT hybrid model)",
      locator := "Section 7.1, printed p. 34" }
  ]
  theorems := [
    Yao.oneSided_output_of_mem_support,
    Yao.output_of_mem_support,
    Yao.isPPT_oneSidedGarblerSim,
    Yao.isPPT_garblerSim,
    Yao.hybridSemiHonestSecure_oneSided_garbler,
    Yao.hybridSemiHonestSecure_garbler
  ]
  scope := "Defines word-level two-round one-sided and three-round symmetric Yao protocol \
    families over arbitrary projective garbling schemes in the ideal `batchOTWorld` hybrid model, \
    proving exact correctness and certified PPT semi-honest garbler security (without composing \
    concrete 1-out-of-2 OT executions)."
  review := .recorded

register_result "fkn-private-simultaneous-messages-and-barrington-nc1" where
  title := "Feige–Kilian–Naor private simultaneous messages and Kilian-randomized NC¹ PSM"
  topic := "cryptography"
  sources := [
    { paper := FeigeKilianNaor1994, theorem := unverified, locator := unverified },
    { paper := Barrington1989, theorem := unverified, locator := unverified },
    { paper := IshaiKushilevitz1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    fknAddPSM_correct,
    fknAddPSM_private,
    fknEqPSM_correct,
    fknEqPSM_private,
    fknTruthTablePSM_correct,
    fknTruthTablePSM_private,
    kilianMonoidPSM_correct,
    kilianMonoidPSM_private,
    barrington_nc1_psm
  ]
  scope := "Formalizes the non-interactive multiparty PSM model, exact correctness and perfect \
    privacy of FKN additive, equality, and truth-table PSM protocols, Kilian group randomization \
    of monoid programs, and polynomial-length PSM protocols for `NC 1` via Barrington's `S₅` \
    theorem."
  review := .recorded

register_result "iknp-oblivious-transfer-extension-semi-honest" where
  title := "Fixed-instance IKNP oblivious-transfer extension correctness and semi-honest step"
  topic := "cryptography"
  sources := [
    { paper := IshaiKilianNissimPetrank2003, theorem := unverified,
      locator := "Section 3, Figure 1" },
    { paper := Goldreich2004, theorem := unverified, locator := unverified }
  ]
  theorems := [
    iknp_output_of_mem_support,
    semiHonestAdvantage_iknp_sender,
    semiHonestAdvantage_iknp_receiver
  ]
  scope := "Per-instance fixed-input step for the IKNP OT-extension protocol over any finite \
    additive commutative group `L` in the ideal role-reversed `batchOTSpec` hybrid model (`H`, \
    inputs, and distinguisher fixed; no security parameter or runtime tracking; asymptotic PPT \
    lives in `MPC.IKNP.Family`): exact output correctness, zero-advantage semi-honest receiver \
    privacy against the sender, and exact equality (`=`) relating semi-honest sender-privacy \
    advantage to correlation-robustness advantage of `H`."
  review := .recorded

end

section
open Cslib.Crypto.BellareMicaliOT

register_result "bellare-micali-ot-concrete-finite-control-bounds" where
  title := "Concrete finite-control security bounds and refutations for Bellare–Micali OT"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := unverified, locator := unverified }
  ]
  theorems := [
    bmOTSemiHonestSender_indistinguishableWithin_of_ddh,
    bmOTSemiHonestSenderSecure_of_ddhControlWithin,
    bmOTMaliciousBothMessages_succWithin_of_wordCDH,
    bmOTMaliciousBothMessages_succWithin_of_cdh,
    bmOTMaliciousBothMessagesSecure_of_wordCDHControlWithin,
    bmOTMaliciousBothMessagesSecure_of_cdhControlWithin,
    not_bmOTMaliciousBothMessages_succWithin_const,
    not_bmOTSemiHonestSender_indistinguishableWithin_const
  ]
  scope := "Proves explicit finite-control concrete reductions and asymptotic recoveries for \
    Bellare–Micali 1-out-of-2 OT: semi-honest sender privacy from DDH (with `5 / 2 ^ n` fair-coin \
    slack), malicious-receiver simultaneous-recovery security from CDH/WordCDH (with `6 / 2 ^ n` \
    fair-coin slack), and matching zero-key/zero-CRS tightness refutations."
  review := .recorded

end

section
open Cslib.Crypto.DecodablePrimeOrderGroupFamily

register_result "chou-orlandi-ot-rom-sender-privacy-from-cdh" where
  title := "Chou–Orlandi 1-out-of-2 oblivious transfer ROM sender privacy from CDH and DDH"
  topic := "cryptography"
  sources := [
    { paper := ChouOrlandi2015, theorem := unverified, locator := unverified }
  ]
  theorems := [
    isOraclePPTOn_coSim,
    isPPTOn_coToSqDH,
    advantage_coSenderReal_coSenderIdeal_le,
    CDH.coSenderPrivacy,
    DDH.coSenderPrivacy
  ]
  scope := "Proves single-instance static non-UC ROM sender privacy (`COSenderPrivacy`, where \
    receiver `R` outputs a single `Bool` with no auxiliary input `z` and no joint `(m₀, m₁)` \
    post-distinguisher, and `coSenderEncOracle` hashes `k_i` alone rather than `(A, B, k_i)`) \
    for word-level 1-out-of-2 Chou–Orlandi OT under `CDH` and under `DDH` (additionally assuming \
    negligible `1 / m n` with `m n ≤ F.order d`), certifying both `coSim` and `coToSqDH`."
  review := .recorded

end

section
open Cslib.Crypto.Protocols.OT.ObliviousKEM

register_result "plain-model-batched-base-ot-from-oblivious-kem" where
  title := "Batched 2-message plain-model base-OT from an oblivious-key-sampling KEM"
  topic := "cryptography"
  sources := [
    { paper := HofheinzHoevelmannsKiltz2017, theorem := unverified,
      locator := "Section 2.2 (KEM syntax)" }
  ]
  theorems := [
    correct_of_failProb_eq_zero,
    corruptSenderAdvantage_toTwoMsgBaseOTScheme_le,
    corruptReceiverAdvantage_toTwoMsgBaseOTScheme_le
  ]
  scope := "Constructs a plain-model (no CRS) 2-message receiver-first `d`-instance 1-out-of-2 \
    base-OT scheme from any `ObliviousKEM` over arbitrary finite seeds and additive message \
    groups, proving exact correctness when decapsulation error is zero and concrete per-slot \
    hybrid bounds for corrupted-sender and corrupted-receiver semi-honest privacy."
  review := .recorded

end

section
open Cslib.Crypto.Garbling

register_result "freexor-garbling-correctness-and-ccr-privacy" where
  title := "Free-XOR circuit garbling correctness, table size, and CCR privacy reduction"
  topic := "cryptography"
  sources := [
    { paper := KolesnikovSchneider2008, theorem := unverified, locator := unverified },
    { paper := ChoiKatzKumaresanZhou2012, theorem := unverified, locator := unverified },
    { paper := GuoKatzWangYu2020, theorem := unverified, locator := unverified }
  ]
  theorems := [
    FreeXOR.card_garbledRow,
    FreeXOR.Garbled.run_garbleWith,
    FreeXOR.View.run_simulateWith,
    FreeXOR.isQueryBounded_reduction,
    FreeXOR.isTweakUnique_reduction,
    FreeXOR.advantage_realGame_simGame
  ]
  scope := "Formalizes Free-XOR garbling over any key group with `k + k = 0`: garbled tables \
    contain rows only for non-free gates, honest evaluation reproduces circuit output, and \
    `advantage_realGame_simGame` is a fixed-instance concrete reduction step (fixed `C, x, H, D`, \
    no hardness assumption, no runtime tracking; asymptotic `prv.sim` lives in `FreeXOR.PrvSim`) \
    via a tweak-unique query-bounded CCR reduction."
  review := .recorded

register_result "arithmetic-garbling-bit-composition-over-zmod-pk" where
  title := "Bit composition and linear-combination gadget for arithmetic garbling over ℤ/p^k"
  topic := "cryptography"
  sources := [
    { paper := LiLiu2024, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Arithmetic.bitComp_bitDecomp,
    Arithmetic.linCompEval_linCompTable,
    Arithmetic.eval_activeShares
  ]
  scope := "Proves exact inversion of fixed-position radix-`p` bit decomposition over `ℤ/p^k`, \
    correctness of the point-and-permute linear-combination garbling gadget `linCompTable` / \
    `linCompEval`, and exact uniformity of active additive shares once pads are removed."
  review := .recorded

end

section
open Cslib.Crypto.Protocols.SecretSharing.Shamir

register_result "shamir-secret-sharing-homomorphisms-and-marginal-uniformity" where
  title := "Shamir secret-sharing linear/multiplicative homomorphisms and marginal uniformity"
  topic := "cryptography"
  sources := [
    { paper := Shamir1979, theorem := unverified, locator := unverified },
    { paper := BenOrGoldwasserWigderson1988, theorem := unverified, locator := unverified },
    { paper := AsharovLindell2017, theorem := unverified, locator := unverified }
  ]
  theorems := [
    reconstruct_share_add,
    reconstruct_share_smul,
    reconstruct_share_sum,
    reconstruct_mul_share_eq_mul,
    uniformOfFintype_map_restrict_share
  ]
  scope := "Extends Shamir `(t, n)` secret sharing over finite fields with linear reconstruction \
    homomorphisms, the degree-`2t` multiplicative property (`reconstruct_mul_share_eq_mul`), and \
    exact marginal uniformity of share vectors restricted to any unauthorized coalition."
  review := .recorded

register_result "shamir-robust-reconstruction-and-welch-berlekamp" where
  title := "Robust Shamir secret reconstruction via Reed–Solomon Welch–Berlekamp decoding"
  topic := "cryptography"
  sources := [
    { paper := Shamir1979, theorem := unverified, locator := unverified },
    { paper := ReedSolomon1960, theorem := unverified, locator := unverified },
    { paper := WelchBerlekamp1986, theorem := unverified, locator := unverified },
    { paper := BenOrGoldwasserWigderson1988, theorem := unverified, locator := unverified }
  ]
  theorems := [
    mem_reedSolomon_iff_exists_share,
    hammingDist_share_ge,
    robustReconstruct_share_eq_some,
    robustReconstruct_bgw_eq_some,
    robustReconstruct_eq_some_iff
  ]
  scope := "Identifies Shamir sharings with Reed–Solomon codewords of minimum distance `n - t` \
    and proves exact secret recovery of `noncomputable` Welch–Berlekamp decoding under up to `e` \
    active corruptions whenever `2 * e + t < n` (including the BGW threshold `n ≥ 3t + 1`)."
  review := .recorded

end

section
open Cslib.Crypto.Protocols.VOLE

register_result "vole-it-mac-homomorphism-binding-and-linear-sigma" where
  title := "VOLE IT-MAC homomorphisms, 1/|F| binding, and VOLE-in-the-head linear Sigma"
  topic := "cryptography"
  sources := [
    { paper := BoyleCGIKS2019, theorem := unverified, locator := unverified },
    { paper := BaumBMRS2023, theorem := unverified, locator := unverified }
  ]
  theorems := [
    VOLECorrelation.Valid.linearComb,
    voleCommitWitness_uniform,
    toOuterMeasure_voleVerifyOpening_le,
    voleMulCheck_iff_of_ne_zero,
    voleInTheHeadSigma_complete,
    voleInTheHeadSigma_specialSoundness,
    voleInTheHeadSigma_specialHVZK
  ]
  scope := "Formalizes VOLE correlations and IT-MACs over commutative rings and fields: additive \
    homomorphism, uniform witness commitment masking, unconditional `1 / |F|` opening binding, \
    QuickSilver multiplication check equivalence, and `voleInTheHeadSigma` (which is \
    `SigmaProtocol.linear` in VOLE notation and does not establish VOLE-in-the-head security of \
    Baum et al., with special soundness requiring prime `q` and no PPT certificates)."
  review := .recorded

register_result "quicksilver-higher-degree-vole-checks-and-act-batching" where
  title := "Arbitrary-degree QuickSilver VOLE checks, full-view ZK, and ACT V1 batching"
  topic := "cryptography"
  sources := [
    { paper := YangSarkarWengWang2021, theorem := unverified, locator := unverified },
    { paper := BaumBMRS2023Eprint, theorem := unverified, locator := unverified },
    { paper := VOLEACT2026, theorem := unverified, locator := unverified }
  ]
  theorems := [
    qsMaskedCheck_complete,
    qsMaskedCheckView_eq_simulate,
    qsMaskedCheckReceiverView_eq_simulate,
    toOuterMeasure_qsCheck_le,
    toOuterMeasure_qsHomogScalarBatch_le,
    toOuterMeasure_qsHomogLinearBatch_le,
    toOuterMeasure_actV1_domainSeparated_qs_of_zkBinding_le
  ]
  scope := "Formalizes degree-`d` QuickSilver VOLE polynomial constraint checks for arbitrary `d \
    ≥ 1`: completeness, single-execution ideal-world full-view simulation equalities for honest \
    and role-local adaptive receivers (uncertified simulator efficiency) using `d - 1` VOLE \
    masks, scalar-power and linear batching soundness bounds, and a conditional single-shot \
    interactive Round-2+3 ACT V1 soundness step assuming ZK-binding `hzk` (`ε_zk`, not \
    Fiat–Shamir multi-round soundness)."
  review := .recorded

end

register_result "fnp-psi-word-level-client-privacy-from-paillier" where
  title := "Certified word-level client-message privacy for FNP PSI under Paillier IND-CPA/DCR"
  topic := "cryptography"
  sources := [
    { paper := FreedmanNissimPinkas2004, theorem := unverified, locator := unverified },
    { paper := KatzLindell2020, theorem := unverified,
      locator := "Construction 15.11 & Theorem 15.13 (underlying Paillier IND-CPA)" },
    { paper := BonehShoup2023, theorem := unverified,
      locator := "Section 11.2, printed pp. 436–437 (IND-CPA game)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.FNPPSI.isPPTOn_fnpWordClientMsg,
    Cslib.Crypto.Protocols.FNPPSI.isPPT_fnpWordHybridAdversary,
    Cslib.Crypto.Protocols.FNPPSI.advantage_fnpWordClientGame_eq,
    Cslib.Crypto.Protocols.FNPPSI.INDCPAOn.fnpWordClientPrivate,
    Cslib.Crypto.Protocols.FNPPSI.DCR.fnpWordClientPrivate
  ]
  scope := "Certifies strict-PPT word-level Paillier encryption of root-polynomial coefficients \
    for Freedman–Nissim–Pinkas PSI and proves a tight zero-approximation-error dyadic-slot hybrid \
    reduction yielding client-message privacy only (for a unary poly-time client set-size \
    schedule `nX`, not server privacy or full protocol correctness) under Paillier IND-CPA and \
    DCR (with `DCR.fnpWordClientPrivate` inheriting the prime-size hypothesis `hsize` on `gen`)."
  review := .recorded

register_result "circuit-psi-semi-honest-opprf-eq-hybrid" where
  title := "Semi-honest Circuit-PSI correctness and privacy in the (F_OPPRF, F_EQ)-hybrid model"
  topic := "cryptography"
  sources := [
    { paper := RindalSchoppmann2021, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.CircuitPSI.circuitPSIFunctionality_shares_reconstruct,
    Cslib.Crypto.Protocols.CircuitPSI.circuitPSIHybrid_sender_closeTo_sim,
    Cslib.Crypto.Protocols.CircuitPSI.circuitPSIHybrid_correct_closeTo,
    Cslib.Crypto.Protocols.CircuitPSI.circuitPSIHybrid_receiver_closeTo_sim
  ]
  scope := "Formalizes two-party Circuit-PSI with stash-0 Cuckoo hashing and simple-hash sender \
    expansion in the ideal `(F_OPPRF, F_EQ)`-hybrid model, proving additive share reconstruction \
    and statistical `CloseTo` correctness, sender privacy, and receiver privacy bounds."
  review := .recorded

register_result "dh-oprf-rom-pseudorandomness-from-cdh" where
  title := "Computational ROM pseudorandomness of Diffie–Hellman OPRF1 and OPRF2 from CDH"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Equation (11.21) and Exercise 11.3",
      locator := "Section 11.6.3, printed pp. 454–456 & 458" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.OPRF.isPPTOn_oprfToCDHWord,
    Cslib.Crypto.Protocols.OPRF.WordCDH.oprfWordPRF,
    Cslib.Crypto.Protocols.OPRF.CDH.oprfWordPRF,
    Cslib.Crypto.Protocols.OPRF.closeTo_oprf2_deviating_sender_rom_eval
  ]
  scope := "Certifies a uniform strict-PPT ROM reduction from `F'(k, x) = H'(x, k • H(x))` \
    pseudorandomness to standard `CDH` (covering both unkeyed `OPRF1` and public-keyed `OPRF2`), \
    together with the deviating-sender wrong-output closeness bound for `OPRF2`."
  review := .recorded

register_result "okvs-opprf-table-layer-ideal-oprf-hybrid" where
  title := "Programmed-query OKVS-based OPPRF table correctness and sender privacy"
  topic := "cryptography"
  sources := [
    { paper := GarimellaPinkasRosulekTrieuYanai2021, theorem := unverified, locator := unverified },
    { paper := RindalSchoppmann2021, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.OPPRF.idealOPRFTableDist_eval_correct_le,
    Cslib.Crypto.Protocols.OPPRF.idealOPRFTableDist_programmed_sender_privacy_closeTo_sim,
    Cslib.Crypto.Protocols.OPPRF.idealOPRFTableDist_unqueried_closeTo_uniform
  ]
  scope := "Formalizes the static programmed-query multi-column OKVS table layer of an OPPRF over \
    any seeded fallible linear OKVS in the ideal-OPRF hybrid model (aborting on encoder failure), \
    proving evaluation correctness, simulated sender privacy via `noncomputable` \
    `idealOPRFReceiverSim` (receiving `|Q|` and `keys '' Q`), and statistical closeness to \
    uniform of the encoded table when no programmed keys are queried (`Q = ∅`; unprogrammed-key \
    output uniformity is out of scope)."
  review := .recorded

register_result "client-preprocessing-single-server-pir-framework" where
  title := "Client-preprocessing single-server PIR correctness and invariant-based privacy"
  topic := "cryptography"
  sources := [
    { paper := ZhouParkZhengShi2024, theorem := "Definition 3.1 (model)",
      locator := "Section 3.1" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PIR.Preprocessing.Scheme.isCorrect_iff,
    Cslib.Crypto.Protocols.PIR.Preprocessing.Scheme.IsPerfectlyPrivateWith.privacyAdvantage_eq_zero,
    Cslib.Crypto.Protocols.PIR.Preprocessing.Scheme.isPerfectlyPrivateWith_of_invariant
  ]
  scope := "Formalizes the offline-preprocessing / online-query-and-refresh single-server PIR \
    model, characterizing multi-query correctness and proving that maintaining a \
    database-independent hint-state invariant guarantees zero-advantage adaptive server privacy."
  review := .recorded

register_result "path-oram-prepopulated-exponential-stash-overflow" where
  title := "Path ORAM exponential stash-overflow bound in the pre-populated tree model"
  topic := "cryptography"
  sources := [
    { paper := StefanovEtAl2013,
      theorem := "Theorem 1 (pre-populated step, rational Chernoff constants)",
      locator := "arXiv:1202.5150v3, Section 5, p. 10" },
    { paper := StefanovEtAl2018,
      theorem := "Theorem 1 (pre-populated step, rational Chernoff constants)",
      locator := "arXiv:1202.5150v3, Section 5, p. 10" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.ORAM.PathORAM.pathORAM_stash_overflow_bound
  ]
  scope := "Proves the pre-populated-tree exponential stash-overflow tail bound `Pr[stash.length \
    > R] ≤ 42 * (3 / 5) ^ R` for bucket capacity `Z ≥ 5` and `N ≤ 2 ^ L` after any sequence of \
    `q` Path ORAM operations (using rational Chernoff constants rather than the numerical `14 * \
    0.6002 ^ R` optimization)."
  review := .recorded

section
open Cslib.Crypto.Protocols.Threshold

register_result "lindell17-two-party-ecdsa-algebraic-core-and-simulation" where
  title := "Lindell '17 two-party ECDSA correctness, statistical simulation, and leakage step"
  topic := "cryptography"
  sources := [
    { paper := Lindell2017ECDSA, theorem := unverified, locator := unverified },
    { paper := Lindell2021ECDSA, theorem := unverified, locator := unverified },
    { paper := Paillier1999, theorem := unverified, locator := unverified }
  ]
  theorems := [
    ecdsaVerify_ecdsaSign,
    lindell2PSign_correct,
    lindell_party1_session_view_stat_sim_le,
    eval_lindellParty2RealView_eq_hybrid,
    lindell_malformed_c3_leakage
  ]
  scope := "Formalizes the algebraic core and fixed-instance ideal-sampling steps of Lindell's \
    Paillier-assisted two-party ECDSA signing protocol over an abstract prime-order group: \
    signing correctness, statistical Party-1 session-view simulation, Party-2 hybrid view \
    equality, and an active malformed-ciphertext selective-failure leakage counterexample."
  review := .recorded

end
