/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.GGM
import CslibFrontier.Crypto.Models.AIROM
import CslibFrontier.Crypto.Models.ConstructiveCrypto
import CslibFrontier.Crypto.Models.Indifferentiability

/-!
# Collected results: Idealized cryptographic models

Result registry entries covering the five idealized cryptographic model families in
`CslibFrontier/Crypto/Models/`: Generic Group Model (GGM) DDH lower bounds and the structural
GGM-to-AGM compiler bridge, Algebraic Group Model (AGM) reductions to Discrete Log and `q`-SDH,
Auxiliary-Input Random Oracle Model (`AI-ROM`) bit-fixing presampling and preimage/OWF inversion
bounds, Constructive Cryptography (`ConstructsWith` / `Constructs`) composition and call-bounded
statistical UC adapters, and single-stage indifferentiability composition with plain
Merkle–Damgård MAC and multi-stage prefix-compression separations.
-/

section
open Cslib.Crypto.Models.GGM

register_result "ggm-ddh-lower-bound" where
  title := "Generic Group Model Decisional Diffie–Hellman lower bound"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    advantage_ggmDdh_le_choose,
    advantage_ggmDdh_le,
    le_of_half_le_advantage_ggmDdh,
    indistinguishableWithError_ggmDdh
  ]
  scope := "Library-original formalization in this library's Shoup-style `GenericGroup` model \
    (primary-source check of Boneh–Shoup v0.6 Section 16.3, printed pp. 692–695 / PDF pp. 708–711, \
    and Section 16.7 Exercise 16.5, printed p. 708 / PDF p. 724, confirms Theorem 16.3 covers \
    discrete log and Exercise 16.5 covers CDH/ICDH with no numbered DDH theorem or exercise; \
    Shoup 1997 uses a different binary-operation oracle and composite-order statement). For prime \
    group order `q`, finite handle space `S` admitting an injection `ZMod q ↪ S`, and any \
    `T`-query adaptive generic adversary `A : S → S → S → S → ProbOracleComp (GroupOracleSpec \
    q S) Bool`, proves the concrete DDH advantage bounds `3 * C(3T + 4, 2) / q` \
    (`advantage_ggmDdh_le_choose`) and `3 * (3T + 4)² / (2q)` (`advantage_ggmDdh_le`), the \
    half-advantage lower bound `q ≤ 3 * (3T + 4)²` (`le_of_half_le_advantage_ggmDdh`), and the \
    family-level `Game.IndistinguishableWithError` lift (`indistinguishableWithError_ggmDdh`) via \
    `GenericGroup.advantage_distGame_le` and bivariate degree-2 Schwartz–Zippel. Query-bounded \
    information-theoretic model (no runtime bound); non-vacuity and concrete `T`-query bounds are \
    checked in `CslibFrontierTests/Crypto/GenericGroup.lean`."
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews, not human review) on 2026-12-23 at commit \
    5d3d6379e7 against Boneh–Shoup v0.6 (BonehShoup_0_6.pdf, 1,130 pp., SHA-256 67bc4507: \
    Section 16.3 printed pp. 692–695 / PDF pp. 708–711 and Section 16.7 Exercise 16.5 printed \
    p. 708 / PDF p. 724). Opened GGM.lean, GenericGroup/Basic.lean, ggmDdhRealGame, \
    ggmDdhRandGame, and advantage_ggmDdh_le_choose; confirmed Chapter 16 has no numbered DDH \
    theorem or exercise, so keeping `original := true, sources := []` is faithful."

register_result "ggm-to-agm-compiler-bridge" where
  title := "Online GGM-to-AGM linear representation compiler bridge"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    map_fst_compileGGMToAGM_eq_runGroupOracle,
    isValidAlgebraicRep_of_mem_support_compileGGMToAGM,
    exists_some_isValidAlgebraicRep_of_mem_support_compileGGMToAGM
  ]
  scope := "Library-original structural bridge motivated by the Algebraic Group Model literature \
    (background: Fuchsbauer–Kiltz–Loss 2018, ePrint 2017/620; primary PDF unavailable without \
    paywall or anti-bot challenge, so no section/theorem locators are claimed). Compiles any \
    `ProbOracleComp (GroupOracleSpec q G) G` executing against the concrete additive group oracle \
    `GenericGroup.groupAnswer q g` into a stateful linear-representation tracker `compileGGMToAGM` \
    whose first-component output distribution matches `runGroupOracle` identically \
    (`map_fst_compileGGMToAGM_eq_runGroupOracle`). Every `(z, some coeffs)` in the support \
    satisfies `AGM.IsValidAlgebraicRep coeffs (g :: rest) z` \
    (`isValidAlgebraicRep_of_mem_support_compileGGMToAGM`), and every tracked generic program \
    satisfying the inductive `IsTrackedGGMProg g {x | x ∈ g :: rest}` invariant (whose `.op` \
    operands and returned output come from the initial basis or prior oracle replies) always \
    emits `some coeffs` with a valid representation \
    (`exists_some_isValidAlgebraicRep_of_mem_support_compileGGMToAGM`). Operates over the \
    unrandomized concrete group oracle `groupAnswer q g` rather than randomized handle encodings."
  review := .recorded

end

section
open Cslib.Crypto.Models.AGM

register_result "agm-single-relation-and-cdh-dlog-equivalence" where
  title := "Algebraic Group Model single-relation extraction and CDH–DiscreteLog equivalence"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isPPT_agmSingleRelToDL,
    succProbability_agmSingleRelGame_le_discreteLogGame,
    negligible_agmSingleRelGame_of_discreteLog,
    agmCDH_exponent_relation,
    isPPT_agmCDHToDL,
    succProbability_agmCDHGame_le_two_mul_discreteLogGame,
    negligible_agmCDHGame_of_discreteLog,
    isPPT_dlToAGMCDH,
    succProbability_discreteLogGame_le_agmCDHGame,
    discreteLog_iff_negligible_agmCDHGame
  ]
  scope := "Library-original uniform strict-PPT formalization of straight-line Algebraic Group \
    Model reductions over any `PrimeOrderGroupFamily` (background: Fuchsbauer–Kiltz–Loss 2018, \
    ePrint 2017/620; primary PDF unavailable without paywall or anti-bot challenge, so no \
    section/theorem locators are claimed). Proves exact single-target algebraic-relation \
    extraction into `PrimeOrderGroupFamily.discreteLogGame` \
    (`succProbability_agmSingleRelGame_le_discreteLogGame`, \
    `negligible_agmSingleRelGame_of_discreteLog`), the quadratic CDH exponent relation \
    (`agmCDH_exponent_relation`), the uniform strict-PPT coin-flipping linear-case-split \
    reduction `agmCDHToDL` (valid for all prime orders including `q = 2` without quadratic \
    root-finding) with loss `2 * succProbability (discreteLogGame ...) + 2 / 2 ^ n` (using \
    `sampleExp` approximate exponent sampling, yielding `negligible_agmCDHGame_of_discreteLog`), \
    the tight converse uniform strict-PPT reduction `dlToAGMCDH`, and the asymptotic equivalence \
    `F.DiscreteLog setup ↔ ∀ A : AGMCDHAdversary F, A.IsPPT → Negligible (agmCDHGame ...)` \
    (`discreteLog_iff_negligible_agmCDHGame`). Word-level straight-line list representations \
    (`IsValidWordAlgebraicRep` via `groupMsmWord`); non-interactive challenge games without \
    adaptive group-oracle queries."
  review := .recorded

register_result "agm-srs-poly-relation-qsdh-reduction" where
  title := "Algebraic Group Model adaptive SRS polynomial-relation reduction to q-SDH"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isValidSRSPolyRel_iff_groupMsmWord_zero,
    isPPT_agmSRSPolyRelToQSDH,
    succProbability_agmSRSPolyRelGame_le_qsdhGame
  ]
  scope := "Library-original uniform strict-PPT formalization over `PairingGroupFamily` \
    (background: Fuchsbauer–Kiltz–Loss 2018, ePrint 2017/620; primary PDF unavailable without \
    paywall or anti-bot challenge). Characterizes non-trivial structured-reference-string (SRS) \
    polynomial relations in `G₀` (`isValidSRSPolyRel_iff_groupMsmWord_zero`) and reduces any \
    uniform strict-PPT `AGMSRSPolyRelAdversary` against a degree schedule `deg` to \
    `BonehBoyenSig.qsdhGame` via `agmSRSPolyRelToQSDH` (`isPPT_agmSRSPolyRelToQSDH`), proving \
    the unconditional concrete bound `succProbability (agmSRSPolyRelGame ...) ≤ succProbability \
    (qsdhGame ... (agmSRSPolyRelToQSDH P A)) + deg n * succProbability (qsdhGame ... \
    (qsdhGuessGen P)) + 1 / 2 ^ n` (`succProbability_agmSRSPolyRelGame_le_qsdhGame`, shifting a \
    `sampleExp` challenge with `1 / 2 ^ n` statistical loss). The asymptotic lift \
    `negligible_agmSRSPolyRelGame_of_qsdhHard` stays documented in `AGM.lean` rather than \
    registered here because `BonehBoyenSig.QSDHHard` is classified `novel` in `assumptions.md`. \
    Exercised in `CslibFrontierTests/Crypto/BonehBoyenSigSecurity.lean`."
  review := .recorded

end

section
open Cslib.Crypto.AIROM

register_result "airom-bit-fixing-presampling-engine" where
  title := "AI-ROM dense decomposition and bit-fixing presampling reductions"
  topic := "cryptography"
  original := false
  sources := [
    { paper := CorettiDodisGuoSteinberger2018,
      theorem := "Lemma 1, Claims 2–3, and Theorems 5–6",
      locator := "Sections 2.1–2.2 and Appendix A (Definition 1, Lemma 1, Claims 2–3, \
        Theorems 5–6, Claims 25–26), printed pp. 10–16 and 40–41 / PDF pp. 11–17 and 41–42 \
        (author full version)" }
  ]
  theorems := [
    dense_to_bitFixing_search,
    dense_to_bitFixing_distinguish,
    exists_dense_decomposition_of_mass_le,
    exists_dense_decomposition_of_minEntropy,
    airom_to_bfrom_search_of_le,
    airom_to_bfrom_search,
    airom_to_bfrom_search_two,
    airom_to_bfrom_distinguish_exp_of_le,
    airom_to_bfrom_distinguish_of_le,
    airom_to_bfrom_distinguish
  ]
  scope := "Information-theoretic query-bounded formalization of the bit-fixing presampling \
    technique of Coretti–Dodis–Guo–Steinberger (2018) (sharpening Unruh 2007, whose primary PDF \
    was not locally inspected due to paywall/anti-bot gating). Proves that `(P, δ)`-dense oracle \
    distributions (Definition 1 with reparameterized density `δ_Lean = δ_CDGS * log₂ |R|` to \
    avoid division by zero when `|R| = 1`) satisfy multiplicative search transfer \
    `exp(log 2 * T * δ)` (`dense_to_bitFixing_search`) and distinguishing transfer \
    `1 - exp(-(log 2 * T * δ))` (`dense_to_bitFixing_distinguish`, matching Claim 3's \
    intermediate `1 - M^{-T δ'}` bound on printed p. 12), constructs the greedy \
    maximal-violating-subset decomposition into `(P, δ)`-dense components plus a bounded tail \
    (`exists_dense_decomposition_of_{mass_le,minEntropy}`, matching Claim 2 and Appendix A \
    Claims 25–26), and lifts `(P, T)`-`BF-ROM` search and distinguishing bounds to \
    `(S, T)`-`AI-ROM` adversaries (`airom_to_bfrom_{search,search_two,distinguish}`, matching \
    Lemma 1 and Theorems 5–6). Deviations from CDGS18: information-theoretic `(S, T)`-attackers \
    without the extra time/space parameter `p` of Section 5; deterministic offline preprocessing \
    `preprocess : (D → R) → BitString S` (WLOG for maximizing info-theoretic success or \
    distinguishing advantage); uniform per-fiber `δ = (S + slack) / P` with `slack = log₂(1/γ) \
    > 0` removes Lemma 1's `T < P` hypothesis; two-game distinguishing advantage `|Pr[G₀] - \
    Pr[G₁]|` incurs `2 * log 2` where CDGS18 Theorem 5 uses single-game `Adv = 2|Succ - 1/2|`."
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews, not human review) on 2026-12-23 at commit \
    5d3d6379e7 against CorettiDodisGuoSteinberger2018 (https://cs.nyu.edu/~dodis/ps/\
    presampling.pdf, 45 pp., SHA-256 4278c6c2: Section 2.1 Def. 1 & Lem. 1 printed p. 10 / PDF \
    p. 11, Claims 2–3 printed pp. 11–12 / PDF pp. 12–13, Section 2.2 Thms. 5–6 printed pp. \
    15–16 / PDF pp. 16–17, Appendix A Claims 25–26 printed pp. 40–41 / PDF pp. 41–42). Opened \
    IsDenseOn, IsDense, BitFixingOracle, AIROMAdversary, and all 10 listed theorems in \
    AIROM/Core.lean; verified exact correspondence up to the documented information-theoretic \
    specialization, `δ` reparameterization, `slack = log₂(1/γ)`, and two-game `2 * log 2` factor."

register_result "airom-preimage-and-owf-inversion-bounds" where
  title := "AI-ROM and BF-ROM OWF inversion bounds, preimage search, and full-table tightness"
  topic := "cryptography"
  original := false
  sources := [
    { paper := CorettiDodisGuoSteinberger2018,
      theorem := "Theorem 7 (AI-ROM random-oracle OWF inversion)",
      locator := "Section 3.1, Theorem 7, printed pp. 17–18 / PDF pp. 18–19 (author full version)" }
  ]
  theorems := [
    bfrom_roInvert_le,
    airom_roInvert_le,
    airom_roInvert_le_two,
    negligible_airom_roInvert
  ]
  corollaries := [
    pointUpdate_sensitivity_le,
    bfrom_roPreimage_le,
    airom_roPreimage_le,
    succProbability_roInvertGame_fullTable,
    negligible_airom_roPreimage,
    negligible_airom_distinguish
  ]
  scope := "Concrete and asymptotic formalization of Coretti–Dodis–Guo–Steinberger (2018) \
    Section 3.1 Theorem 7 for random-oracle one-way-function inversion in the `BF-ROM` and \
    `AI-ROM`, together with companion random-target preimage bounds, oracle update sensitivity, \
    the zero-query full-table break, and asymptotic distinguishing lift (background: Unruh 2007, \
    whose primary PDF was not locally inspected due to paywall/anti-bot gating). Proves the \
    unconditional concrete `(P, T)`-`BF-ROM` inversion bound `(P + T + 1) / |D| + (P + T + 1) / \
    |R|` (`bfrom_roInvert_le`, avoiding CDGS18's `P + T < N/2` hypothesis), the concrete \
    `(S, T)`-`AI-ROM` presampling lifts (`airom_roInvert_le`, `airom_roInvert_le_two` giving \
    `2 * ((P + T + 1)/|D| + (P + T + 1)/|R|) + 2^(-slack)` whenever `(S + slack) * (T + 2) ≤ P`, \
    recovering CDGS18's `Õ((ST + T)/min(N, M))` scaling), and the asymptotic `Negligible` lift \
    (`negligible_airom_roInvert`). Deviations from CDGS18 Theorem 7: the OWF challenger \
    explicitly makes 2 oracle queries (`T_exp = T + 2`) rather than assuming `A₂` queries its \
    own output (`T_comb = T + 1`); information-theoretic `(S, T)`-attackers with deterministic \
    preprocessing. Companion corollaries record single-point sensitivity \
    (`pointUpdate_sensitivity_le`), random-target preimage bounds (`bfrom_roPreimage_le`, \
    `airom_roPreimage_le`, `negligible_airom_roPreimage`), the full-table break \
    `succProbability_roInvertGame_fullTable` (probability `1` when `|R → D| ≤ 2 ^ S`), and the \
    asymptotic Theorem 5 distinguishing lift (`negligible_airom_distinguish`). Finite \
    non-vacuity and tightness checks are embedded in `AIROM.lean`."
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews, not human review) on 2026-12-23 at commit \
    5d3d6379e7 against CorettiDodisGuoSteinberger2018 (https://cs.nyu.edu/~dodis/ps/\
    presampling.pdf, 45 pp., SHA-256 4278c6c2: Section 3.1 Theorem 7, printed pp. 17–18 / PDF \
    pp. 18–19). Opened roInvertGame, roPreimageGame, the 4 primary Theorem 7 inversion theorems, \
    and all 6 companion corollaries in AIROM.lean; verified unconditional BF-ROM bound and \
    explicit-constant AI-ROM lift (`T_exp = T + 2` vs CDGS18 `T_comb = T + 1`)."

end

section
open Cslib.Crypto.Models.ConstructiveCrypto

register_result "constructive-cryptography-composition-and-uc-adapters" where
  title := "Constructive Cryptography serial/parallel composition and call-bounded UC adapters"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    exec_attachLeft_attachRight,
    ConstructsWith.refl,
    ConstructsWith.comp_serial,
    ConstructsWith.comp_parallel,
    Constructs.refl,
    Constructs.comp_serial,
    Constructs.comp_parallel,
    emulatesDummyWithin_of_routed_distAdvantage_le,
    emulatesWithin_of_routed_distAdvantage_le
  ]
  scope := "Library-original Constructive Cryptography algebra and call-bounded statistical UC \
    reverse-transfer adapters built over `UC.Machine`, `SSP.par`, and `Crypto.Game` (tracking \
    #18300; primary background PDFs checked: Maurer–Renner ICS 2011 Theorem 1 p. 11 & Theorem 2 \
    p. 15, and Maurer TOSCA 2011 / LNCS 6993 Definition 3 printed p. 48 / PDF p. 16 & Theorem 1 \
    printed pp. 49–50 / PDF pp. 17–18). Proves left/right converter attachment associativity \
    (`exec_attachLeft_attachRight`), reflexivity plus serial and parallel composition for both \
    class-restricted `ConstructsWith` and unrestricted `Constructs`, and unconditional reverse \
    transfers from uniform call-bounded converter families and routed `distAdvantage` bounds to \
    `UC.EmulatesDummyWithin` / `UC.EmulatesWithin` \
    (`emulatesDummyWithin_of_routed_distAdvantage_le`, \
    `emulatesWithin_of_routed_distAdvantage_le`). The two forward pointwise adapters \
    (`ucEmulatesWithin_to_ccConstructs`, `ucEmulatesDummyWithin_to_ccConstructs`) stay documented \
    in `ConstructiveCrypto.lean` rather than registered here because `Protocols.UC.EmulatesWithin` \
    and `Protocols.UC.EmulatesDummyWithin` are classified `novel` in `assumptions.md`. Kept \
    `original := true` because Maurer (TOSCA 2011) Definition 3 and Theorem 1 require three \
    interfaces `{A, B, E}` and both Condition 1 (honest-only availability `d(π₁^A π₂^B ⊥^E R, \
    ⊥^E S) ≤ ε`) and Condition 2 (indistinguishability security), whereas `ConstructsWith` models \
    only Condition 2 on two interfaces `{H, E}` in `ℝ≥0` (no honest-only availability clause, no \
    asymptotic security-parameter family, and no strict-PPT computational UC bridge)."
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews, not human review) on 2026-12-23 at commit \
    5d3d6379e7 against Maurer2012 (https://crypto.ethz.ch/publications/files/Maurer11.pdf, \
    24 pp., SHA-256 4852a406: Section 5.1 Def. 3 printed p. 48 / PDF p. 16 & Section 5.2 Thm. 1 \
    printed pp. 49–50 / PDF pp. 17–18) and MaurerRenner2011 (https://crypto.ethz.ch/\
    publications/files/MauRen11.pdf, 21 pp., SHA-256 9cf1d916: Thm. 1 p. 11 & Thm. 2 p. 15). \
    Opened ConstructsWith, Constructs, and all 9 listed theorems in ConstructiveCrypto.lean (the \
    2 forward adapters `ucEmulatesWithin_to_ccConstructs` and \
    `ucEmulatesDummyWithin_to_ccConstructs` remain in `ConstructiveCrypto.lean` because \
    `Protocols.UC.EmulatesWithin` and `Protocols.UC.EmulatesDummyWithin` are classified `novel` \
    in `assumptions.md`); confirmed omission of Condition 1 (availability) and 3-interface \
    `{A, B, E}` structure, so `original := true, sources := []` is required."

register_result "constructive-cryptography-otp-and-channel-separations" where
  title := "Constructive Cryptography one-time pad realization and channel separation witnesses"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    otp_exec_eq,
    otp_constructs_confChannel,
    nonSimulatable_resource_advantage_one,
    not_constructs_deadChannel,
    plaintextChannel_eavesdrop_advantage_ge,
    plaintextChannel_not_constructs_confChannel
  ]
  scope := "Library-original concrete realization and non-vacuity/separation witnesses in the \
    `ConstructiveCrypto` two-interface model (tracking #18300; primary background PDF checked: \
    Maurer TOSCA 2011 / LNCS 6993 Sections 3.2–3.3 equation (1), printed pp. 38–40 / PDF pp. \
    6–8). Proves that the finite-abelian-group one-time pad converter `otpConverter G` constructs \
    a confidential channel `confChannel G` from a shared uniform key resource in parallel with an \
    authenticated channel `(keyResource G).parTwo (authChannel G)` with exact error `0` \
    (`otp_exec_eq`, `otp_constructs_confChannel`). Proves complementary impossibility witnesses: \
    an observable resource cannot construct a dead channel at any `ε < 1` \
    (`nonSimulatable_resource_advantage_one`, `not_constructs_deadChannel`), and the identity \
    converter on a plaintext authenticated channel cannot construct `confChannel G` at any \
    `ε < 1 - |G|⁻¹` (`plaintextChannel_eavesdrop_advantage_ge`, \
    `plaintextChannel_not_constructs_confChannel`). Kept `original := true` because Maurer \
    Sections 3.2–3.3 leaves concrete machine semantics unspecified (p. 39), uses three interfaces \
    `{A, B, E}` with length leakage `|m|`, and omits Condition 1 availability until Section 5.1, \
    whereas Lean gives a concrete `UC.Machine` realization over a fixed finite abelian group `G` \
    leaking only a `Bool` `hasSent` flag in the two-interface single-clause model plus two \
    library-original impossibility witnesses."
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews, not human review) on 2026-12-23 at commit \
    5d3d6379e7 against Maurer2012 (https://crypto.ethz.ch/publications/files/Maurer11.pdf, \
    24 pp., SHA-256 4852a406: Sections 3.2–3.3 eq. (1) printed pp. 38–40 / PDF pp. 6–8). Opened \
    otpConverter, confChannel, authChannel, keyResource, and all 6 theorems in \
    ConstructiveCrypto.lean; confirmed concrete two-interface single-clause realization and \
    library-original impossibility witnesses justify `original := true, sources := []`."

end

section
open Cslib.Crypto

register_result "indifferentiability-single-stage-composition" where
  title := "Query-bounded single-stage indifferentiability composition with MD and Sponge \
    corollaries"
  topic := "cryptography"
  original := false
  sources := [
    { paper := MaurerRennerHolenstein2004,
      theorem := "Theorem 1 (forward information-theoretic direction)",
      locator := "Section 4.2, Definition 3 and Theorem 1, PDF pp. 11–13 (ETH Zurich author \
        copy of LNCS 2951, pp. 21–39)" },
    { paper := CoronDodisMalinaudPuniya2005,
      theorem := "Theorem 2.1 (query-bounded information-theoretic specialization)",
      locator := "Section 2, Definition 2 and Theorem 2.1, printed p. 6 / PDF p. 7 (author full \
        version, 4 September 2007)" },
    { paper := RistenpartShachamShrimpton2011,
      theorem := "Theorem 3.1 (query-bounded information-theoretic case)",
      locator := "Section 3, Theorem 3.1, p. 8 (author full version, 22 June 2011)" }
  ]
  theorems := [
    singleStageRealGame_eq_indiffRealGame,
    singleStageIdealGame_composeSimulator_eq_indiffIdealGame,
    toDistinguisher_costBounded,
    composeSimulator_queryBounded,
    singleStage_composition_succProbability_le,
    singleStage_composition_advantage_le,
    singleStage_composition_advantage_le_nnreal
  ]
  corollaries := [
    singleStage_prefixFreeMD_succProbability_le,
    singleStage_prefixFreeMD_stopBitEncode_succProbability_le,
    singleStage_spongeRF_succProbability_le,
    singleStage_spongeRP_succProbability_le,
    singleStage_spongeRF_pad10star_succProbability_le,
    singleStage_spongeRP_pad10star_succProbability_le
  ]
  scope := "Query-bounded information-theoretic single-stage indifferentiability composition \
    theorem (forward `⇒` direction of Maurer–Renner–Holenstein 2004 Theorem 1, query-bounded \
    specialization of Coron–Dodis–Malinaud–Puniya 2005 Theorem 2.1, and query-only part of \
    Ristenpart–Shacham–Shrimpton 2011 Theorem 3.1), plus six end-to-end hash instantiation \
    corollaries. Primary theorems prove exact distributional equivalences wrapping `(G, A)` as \
    `G.toDistinguisher A` and composing `A` with simulator `S` \
    (`singleStageRealGame_eq_indiffRealGame`, \
    `singleStageIdealGame_composeSimulator_eq_indiffIdealGame`), explicit cost and query-budget \
    transfers (`toDistinguisher_costBounded`, `composeSimulator_queryBounded`, where \
    `S.QueryBounded qS` bounds ideal queries per `P`-call, yielding `qP * qS` total ideal \
    queries matching RSS11 Theorem 3.1), and one-sided (`δ + ε`) and two-game (`δ + ε₁ + ε₂`) \
    composition bounds (`singleStage_composition_succProbability_le`, \
    `singleStage_composition_advantage_le`, `singleStage_composition_advantage_le_nnreal`). \
    Deviations from MRH04/CDMP05/RSS11: proves only the forward (`⇒`) composition direction in a \
    concrete fixed-parameter query-bounded `ProbOracleComp` model without `IsPPT` / `IsOraclePPT` \
    runtime bounds (`t_A, t_S, t_D, t_G` of CDMP05 Theorem 2.1 and RSS11 Theorem 3.1 are not \
    modeled). The six corollaries instantiate `singleStage_composition_succProbability_le` with \
    prefix-free Merkle–Damgård (`stopBitEncode`, `Q² / |H|`) and fixed-output Sponge (`pad10star`, \
    `Q² / |C|` over random transformations and `Q² / |C| + Q(Q - 1) / (2 |R| |C|)` over random \
    permutations); CDMP05 Theorem 3.1 and Bertoni–Daemen–Peeters–Van Assche 2008 Theorems 1–2 \
    are NOT claimed as fulfilled endpoints (tracked under #5293 because `simPrefixFreeMD` has no \
    `t_S = ℓ · O(q²)` runtime bound and the formalized sponge is fixed-output rather than VOF \
    with no `t_S = O(N²)` bound). Instantiation checks live in \
    `CslibFrontierTests/Crypto/HashIndifferentiability.lean`."
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews, not human review) on 2026-12-23 at commit \
    5d3d6379e7 against MaurerRennerHolenstein2004 (https://crypto.ethz.ch/publications/files/\
    MaReHo04.pdf, 19 pp., SHA-256 310bc5f1: Section 4.2 Def. 3 & Thm. 1 PDF pp. 11–13), \
    CoronDodisMalinaudPuniya2005 (https://cs.nyu.edu/~dodis/ps/merkle.pdf, 42 pp., SHA-256 \
    713047fb: Section 2 Def. 2 & Thm. 2.1 printed p. 6 / PDF p. 7), and \
    RistenpartShachamShrimpton2011 (https://hovav.net/ucsd/dist/revindiff.pdf, 30 pp., SHA-256 \
    40b3adb3: Section 3 Thm. 3.1 p. 8); also checked BertoniDaemenPeetersVanAssche2008 \
    (https://keccak.team/files/SpongeIndifferentiability.pdf, 17 pp., SHA-256 455643a0: Thms. \
    1–2 pp. 13, 15) and CDMP05 Thm. 3.1 (printed p. 9 / PDF p. 10) to confirm the 6 MD/Sponge \
    instantiations belong in `corollaries` without claiming CDMP05 Thm. 3.1 or BDPVA08 Thms. \
    1–2 (#5293). Opened SingleStageGame, SingleStageAdversary, toDistinguisher, \
    composeSimulator, all 7 primary theorems, and all 6 corollaries in SingleStage.lean."

register_result "indifferentiability-plain-md-mac-separation" where
  title := "Plain Merkle–Damgård secret-prefix MAC ideal-RO security and length-extension break"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    secretPrefixMacGame_queryBounded,
    secretPrefixMacLenExtAdversary_queryBounded,
    secretPrefixMacGame_mdIter_eq_pure_true,
    pr_secretPrefixMacGame_mdIter_eq_one,
    succProbability_secretPrefixMacGame_ideal_le,
    pr_secretPrefixMacGame_ideal_singleQuery
  ]
  scope := "Library-original quantitative query-bounded separation for the secret-prefix MAC \
    `H(k :: m)` (`secretPrefixMacGame`), delineating why unpadded plain Merkle–Damgård fails \
    indifferentiability composition (tracking #5293; primary background PDF checked: \
    Coron–Dodis–Malinaud–Puniya 2005 full version `merkle.pdf`, Section 1 printed p. 2 / PDF \
    p. 3 and Section 3.2 printed pp. 7–8 / PDF pp. 8–9). Proves that `secretPrefixMacGame` is \
    ideal-RO EUF-CMA secure against every `qF`-RO-query adversary with forgery probability at \
    most `qF / |B| + 1 / |H|` (`succProbability_secretPrefixMacGame_ideal_le`) and exact \
    probability `1 / |H|` for a 1-MAC-query / 0-RO-query adversary \
    (`pr_secretPrefixMacGame_ideal_singleQuery`), yet is forged with probability `1` by an \
    explicit 2-query length-extension adversary (`secretPrefixMacLenExtAdversary`) under \
    unpadded plain Merkle–Damgård `mdIter` (`secretPrefixMacGame_mdIter_eq_pure_true`, \
    `pr_secretPrefixMacGame_mdIter_eq_one`). Kept `original := true` because CDMP05 Sections 1 \
    and 3.2 present `MAC(k, m) = H(k || m)` only as an unnumbered motivating example and do not \
    state or prove the quantitative ideal-RO bound `qF / |B| + 1 / |H|`. Query-bounded \
    `ProbOracleComp` model without computational runtime bounds; checked in \
    `Indifferentiability.lean` and `CslibFrontierTests/Crypto/HashIndifferentiability.lean`."
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews, not human review) on 2026-12-23 at commit \
    5d3d6379e7 against CoronDodisMalinaudPuniya2005 (https://cs.nyu.edu/~dodis/ps/merkle.pdf, \
    42 pp., SHA-256 713047fb: Section 1 printed p. 2 / PDF p. 3 and Section 3.2 printed pp. \
    7–8 / PDF pp. 8–9). Opened secretPrefixMacGame, secretPrefixMacLenExtAdversary, and all 6 \
    theorems in Indifferentiability.lean; confirmed CDMP05 treats secret-prefix MAC only as an \
    unnumbered motivating example without proving the quantitative `qF / |B| + 1 / |H|` ideal-RO \
    bound, so `original := true, sources := []` is faithful."

register_result "indifferentiability-multistage-prefix-compression-separation" where
  title := "Multi-stage prefix-compression counterexample separating indifferentiability from \
    multi-stage composition"
  topic := "cryptography"
  original := false
  sources := [
    { paper := RistenpartShachamShrimpton2011,
      theorem := "Theorem 4.1 and Section 4 (multi-stage CRP counterexample)",
      locator := "Section 4, Figure 3 and Theorem 4.1, pp. 9–10 (author full version, 22 June \
        2011)" }
  ]
  theorems := [
    twoStageCompressionMDAdversary_queryBounded,
    twoStageCompressionRealGame_prefixFreeMD_eq_pure_true,
    pr_twoStageCompressionRealGame_prefixFreeMD_eq_one,
    succProbability_twoStageCompressionIdealGame_le,
    multiStage_composition_separation
  ]
  scope := "Query-bounded formalization of the two-stage challenge-response property (`CRP`) \
    ideal random-oracle bound and multi-stage composition counterexample of \
    Ristenpart–Shacham–Shrimpton (2011) Section 4 (Figure 3 and Theorem 4.1, pp. 9–10). Proves \
    `succProbability_twoStageCompressionIdealGame_le` (every `(q₁, q₂)`-query isolated two-stage \
    ideal adversary succeeds in `twoStageCompressionIdealGame` with probability at most \
    `q₁ / 2^n + |H| * q₂ / (2^n)^L + 1 / |H|`, a strictly sharper `(q₁, q₂)`-split counterpart \
    of RSS11 Theorem 4.1's `q / 2^{p-n} + 1 / 2^r + q / 2^s` at `p = L * n`, `s = n`, \
    `|H| = 2^n = 2^r`) and `multiStage_composition_separation` (combining the proved \
    indifferentiability of prefix-free Merkle–Damgård `stopBitEncode` with 1-query simulator \
    `simPrefixFreeMD` and error `≤ Q² / |H|`, the probability-`1` `(L, 1)`-query real two-stage \
    attack `pr_twoStageCompressionRealGame_prefixFreeMD_eq_one`, and the ideal-RO upper bound). \
    Deviations from RSS11 Section 4: instantiates the online-computable hash break with \
    prefix-free Merkle–Damgård (`stopBitEncode`) rather than RSS11's NMAC example (p. 10); \
    specializes `p = L * n` and `s = n` while generalizing state and output spaces `{0,1}^n, \
    {0,1}^r` to a single finite type `H`; information-theoretic query-bounded `ProbOracleComp` \
    model (omitting the online-computability runtime requirement on p. 10). Concrete numeric \
    separation regimes are checked in `Indifferentiability.lean` and \
    `CslibFrontierTests/Crypto/HashIndifferentiability.lean`."
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews, not human review) on 2026-12-23 at commit \
    5d3d6379e7 against RistenpartShachamShrimpton2011 (https://hovav.net/ucsd/dist/\
    revindiff.pdf, 30 pp., SHA-256 40b3adb3: Section 4, Figure 3 and Theorem 4.1, pp. 9–10). \
    Opened twoStageCompressionIdealGame, twoStageCompressionRealGame, \
    twoStageCompressionMDAdversary, and all 5 listed theorems in Indifferentiability.lean; \
    verified sharper `(q₁, q₂)`-split Theorem 4.1 bound and prefix-free MD online-computable \
    real-world break."

end
