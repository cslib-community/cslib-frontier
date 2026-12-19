/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.Quantum.KeyLowerBound
import CslibFrontier.Crypto.Protocols.Quantum.OneTimePad
import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition
import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStatic
import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticSeparation
import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.Compose
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Realize
import CslibFrontier.Crypto.Quantum.Microcrypt.DistToWeakCore.SelfEst
import CslibFrontier.Crypto.Quantum.Microcrypt.SamplingOWPuzzCore
import CslibFrontier.Crypto.Quantum.QROM.AdaptiveReprogram
import CslibFrontier.Crypto.Quantum.QROM.BcsQrom
import CslibFrontier.Crypto.Quantum.QROM.CollisionQrom
import CslibFrontier.Crypto.Quantum.QROM.CompressedOracle
import CslibFrontier.Crypto.Quantum.QROM.CompressedOracleMulti
import CslibFrontier.Crypto.Quantum.QROM.FiatShamirQrom
import CslibFrontier.Crypto.Quantum.QROM.MerkleQrom
import CslibFrontier.Crypto.Quantum.QROM.PreimageQrom

/-!
# Collected results: QROM, quantum cryptography, Microcrypt, and Universal Composability atlas

Result registry entries covering Zhandry's compressed standard oracle, QROM collision, preimage,
Merkle-binding, Fiat–Shamir, BCS, and adaptive reprogramming bounds, quantum one-time pad and key
entropy lower bounds, Microcrypt one-way puzzle reductions, and Universal Composability
composition, adaptive/static relations, and protocol realizations.
-/

section
open Cslib.Crypto.QROM

register_result "zhandry-compressed-standard-oracle-equivalence" where
  title := "Zhandry's compressed standard oracle equivalence, support bound, and transition norm"
  topic := "cryptography"
  sources := [
    { paper := Zhandry2019, theorem := unverified, locator := unverified },
    { paper := CFHL2021, theorem := unverified, locator := unverified }
  ]
  theorems := [
    stdJointRun_eq_decompAll_compJointRun,
    measureProb_compJointRun_adv_eq_expect,
    compJointRun_support_card_le,
    compJointOracle_transition_norm_le,
    norm_projDB_compJointRun_le
  ]
  scope := "Proves exact equivalence between purified standard and compressed oracle executions \
    for finite additive ranges equipped with a symmetric orthonormal character basis (`BitString` \
    or `ZMod`), adversary output-distribution invariance, database support size `≤ q`, and \
    per-query transition and bad-database projection norm bounds."
  review := .recorded

register_result "zhandry-compressed-oracle-multi-slot-recording-lemma" where
  title := "Multi-slot purified oracle decompression unitaries and Zhandry's recording lemma"
  topic := "cryptography"
  sources := [
    { paper := Zhandry2019, theorem := unverified, locator := unverified },
    { paper := CFHL2021, theorem := unverified, locator := unverified }
  ]
  theorems := [
    decompAll_involutive,
    decompAll_comm_projAdv,
    norm_proj_eq_some_decompSlot_le,
    norm_mismatch_decompAll_le,
    liftAdv_decompAll_comm
  ]
  scope := "Lifts the single-slot compression involution to the multi-slot database register \
    `OracleDB ι Y = ι → Option Y`, proving involutivity and commutativity of `decompAll` with \
    adversary operators and proving Zhandry's multi-slot Recording Lemma \
    (`norm_mismatch_decompAll_le`)."
  review := .recorded

register_result "qrom-collision-resistance-cubic-bound" where
  title := "QROM O(q³/N) collision-resistance bound via Zhandry's compressed oracle"
  topic := "cryptography"
  sources := [
    { paper := Zhandry2019, theorem := unverified, locator := unverified },
    { paper := BHT1998, theorem := unverified, locator := unverified }
  ]
  theorems := [
    qrom_collision_bound,
    qrom_collision_bound_cubic
  ]
  scope := "Proves that any `q`-query `QuantumOracleAlg` over finite domain `ι` and additive \
    range `Y` with `‖A.init‖ ≤ 1` finds a collision `x₁ ≠ x₂`, `H x₁ = H x₂` with probability at \
    most `6 * (q * √q + 2)² / |Y| ≤ (12 * q³ + 48) / |Y|` (explicit constants differ from \
    Zhandry's CRYPTO 2019 constant)."
  review := .recorded

register_result "qrom-multi-target-preimage-quadratic-bound" where
  title := "QROM multi-target preimage bound and bad/good database splitting reduction"
  topic := "cryptography"
  sources := [
    { paper := Zhandry2019, theorem := unverified, locator := unverified }
  ]
  theorems := [
    qrom_bad_good_split_bound,
    qrom_preimage_bound,
    qrom_preimage_bound_quad
  ]
  scope := "Proves the shared bad/good database splitting lemma and shows that any `q`-query \
    `QuantumOracleAlg` (`‖A.init‖ ≤ 1`) finds a preimage in target set `T ⊆ Y` with probability \
    at most `(q * √(6 * |T|) + √(2 * |T|))² / |Y| ≤ (12 * q² + 4) * |T| / |Y|` (explicit \
    constants differ from Zhandry's CRYPTO 2019 constant)."
  review := .recorded

register_result "qrom-merkle-tree-position-binding-bound" where
  title := "Coherent QROM Merkle tree position-binding bound via sequential query augmentation"
  topic := "cryptography"
  sources := [
    { paper := Zhandry2019, theorem := unverified, locator := unverified },
    { paper := BHT1998, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := unverified, locator := unverified }
  ]
  theorems := [
    qrom_merkle_binding_bound,
    qrom_merkle_binding_run_bound
  ]
  scope := "Coherently augments any `q`-query `QuantumOracleAlg` outputting two conflicting \
    depth-`d` Merkle openings at the same root and position with `2 * d` verification queries, \
    yielding the QROM position-binding bound `6 * ((q + 2 * d) * √(q + 2 * d) + 2)² / 2 ^ lam` \
    (single final measurement, no parallel queries or quantum advice)."
  review := .recorded

register_result "qrom-fiat-shamir-rbr-multi-round-soundness" where
  title := "Single-channel multi-round Fiat–Shamir QROM soundness from RBR soundness"
  topic := "cryptography"
  sources := [
    { paper := CMS2019, theorem := unverified, locator := unverified },
    { paper := CanettiCHLRRW2019, theorem := unverified, locator := unverified },
    { paper := Zhandry2019, theorem := unverified, locator := unverified }
  ]
  theorems := [
    norm_projDB_ipFsBadDB_le,
    ip_decide_false_of_not_ipFsBadDB,
    fiat_shamir_rbr_qrom_soundness
  ]
  scope := "Proves adaptive single-channel QROM soundness (`6 * (q + r)² * ε + 2 * r / |Chal|`) \
    for the transcript-chained Fiat–Shamir transform of message-carrying `r`-round public-coin \
    interactive proofs satisfying round-by-round soundness, against purely unitary sequential \
    fixed-query `QuantumOracleAlg` adversaries with a single final measurement."
  review := .recorded

register_result "qrom-bcs-transform-soundness-and-knowledge-soundness" where
  title := "Adaptive QROM soundness and deterministic-RBR knowledge soundness of BCS"
  topic := "cryptography"
  sources := [
    { paper := CMS2019, theorem := unverified, locator := unverified },
    { paper := BenSassonChiesaSpooner2016, theorem := unverified, locator := unverified },
    { paper := Zhandry2019, theorem := unverified, locator := unverified }
  ]
  theorems := [
    bcs_qrom_soundness,
    bcs_qrom_soundness_expanded,
    bcs_qrom_deterministic_rbr_knowledge_soundness,
    bcs_qrom_deterministic_rbr_knowledge_soundness_expanded
  ]
  scope := "Lifts IOP round-by-round soundness and deterministic-extraction RBR knowledge \
    soundness to adaptive two-channel QROM soundness and straight-line online knowledge soundness \
    for Merkle + Fiat–Shamir BCS proofs against `TwoChannelQromAlg` adversaries with fixed \
    deterministic channel-interleaving schedules."
  review := .recorded

register_result "qrom-adaptive-two-stage-and-multi-proof-reprogramming" where
  title := "q₂-independent two-stage and multi-proof QROM adaptive reprogramming bounds"
  topic := "cryptography"
  sources := [
    { paper := AHU2019, theorem := unverified, locator := unverified },
    { paper := DFMS2019, theorem := unverified, locator := unverified }
  ]
  theorems := [
    qrom_twoStage_reprog_pointwise,
    qrom_twoStage_reprog_le,
    qrom_twoStage_salted_reprog_le,
    qrom_multiProof_fs_reprog_le
  ]
  scope := "Proves `q₂`-independent two-stage QROM reprogramming bounds (`2 * q₁ * √δ`, linear in \
    `q₁` via standard O2H rather than Grilo et al.'s `√q₁` uniform-fresh bound) and lifts them to \
    multi-proof salted Fiat–Shamir reprogramming."
  review := .recorded

end

section
open Cslib.Crypto.Protocols.Quantum

register_result "private-quantum-channel-2n-bit-key-lower-bound" where
  title := "The 2n-bit Shannon key-entropy lower bound for private quantum channels"
  topic := "cryptography"
  sources := [
    { paper := AmbainisMoscaTappdeWolf2000,
      theorem := "Theorem 5.3, Corollary 5.4, and Corollary 5.5",
      locator := "Section 5 and Appendix A" }
  ]
  theorems := [
    logb_card_le_entropy_of_basis,
    two_mul_card_le_entropy_of_unentangled,
    four_pow_card_le_of_unentangled,
    two_mul_card_le_entropy_of_pureStates,
    two_mul_card_le_entropy_noAncilla
  ]
  scope := "Proves that any private quantum channel hiding all `n`-qubit states (even restricted \
    to unentangled product states and allowing an arbitrary finite mixed ancilla `ρa`) requires \
    at least `2n` bits of Shannon key entropy and at least `4^n` keys in its support."
  review := .recorded

register_result "quantum-one-time-pad-pauli-twirl-secrecy" where
  title := "Correctness and entanglement-preserving secrecy of the 2n-bit quantum one-time pad"
  topic := "cryptography"
  sources := [
    { paper := AmbainisMoscaTappdeWolf2000, theorem := "Theorem 4.1 (without ancilla)",
      locator := unverified },
    { paper := deWolf2019, theorem := "Exercise 5(b) (single-qubit case)",
      locator := "Chapter 18" }
  ]
  theorems := [
    OneTimePad.decrypt_encrypt,
    OneTimePad.averageCiphertext_eq,
    OneTimePad.averageCiphertext_eq_averageCiphertext,
    OneTimePad.averageCiphertextWith_eq,
    OneTimePad.averageCiphertextWith_eq_of_partialTraceLeft_eq
  ]
  scope := "Proves exact decryption correctness, key-averaged maximal mixing (`1 / 2^n`) via the \
    Pauli twirl over `2n`-bit keys `(a, b)`, and entanglement-preserving secrecy `1 / 2^n ⊗ Tr_A \
    ρ` against a reference system held by an eavesdropper."
  review := .recorded

end

section
open Cslib.Crypto.Quantum.Microcrypt

register_result "microcrypt-sampling-to-distributional-owpuzz-core" where
  title := "Oracle-preserving sampling-to-distributional one-way puzzle reduction core"
  topic := "cryptography"
  sources := [
    { paper := KhuranaTomer2025, theorem := unverified, locator := unverified },
    { paper := Hoeffding1963, theorem := unverified, locator := unverified }
  ]
  theorems := [
    telescoping_mult_approx_of_distInverter_le,
    zeroProbApproximator_of_distInverter_le,
    isPrefixDistOWPuzz_of_zeroProbApproximator_fail,
    isPrefixDistOWPuzz_io_of_zeroProbApproximator_fail_io
  ]
  scope := "Formalizes the probability-level, black-box telescoping reduction from average-case \
    multiplicative approximation of `D_θ(0^n)` to distributional inversion of the prefix \
    conditional puzzle `Samp_pref(D_θ)`. Formalizes the oracle-preserving probability step only \
    (uniform `QPT`/`BQP` runtime wrappers remain out of scope)."
  review := .recorded

register_result "microcrypt-dist-owpuzz-to-weak-owpuzz-self-estimating" where
  title := "Advice-free self-estimating DistOWPuzz to Weak OWPuzz reduction"
  topic := "cryptography"
  sources := [
    { paper := ChungGoldinGray2024, theorem := unverified, locator := unverified },
    { paper := KhuranaTomer2025, theorem := unverified, locator := unverified },
    { paper := ImpagliazzoLuby1989, theorem := unverified, locator := unverified }
  ]
  theorems := [
    distOWPuzz_to_weakOWPuzz_core,
    hashWeakOWPuzzEnsemble_negligible_completeness,
    isWeakOWPuzz_of_selfEstInverter_fail,
    isWeakOWPuzz_of_zeroProbApproximator_fail
  ]
  scope := "Intermediate probability-level steps over unbounded `PMF` maps with no `QPT`/`BQP` \
    runtime or machine-class wrappers (not Chung–Goldin–Gray §10.2 Theorem 33): eliminates \
    hash-length advice `k` via online exact-match phase-transition estimation using zero verifier \
    calls, proving non-asymptotic TV-error bounds, negligible completeness error, and asymptotic \
    chaining to weak one-way puzzles."
  review := .recorded

end

section
open Cslib.Crypto.Protocols.UC

register_result "uc-statistical-call-bounded-subroutine-composition" where
  title := "Single-subroutine replacement and statistical call-bounded static UC composition"
  topic := "cryptography"
  sources := [
    { paper := Canetti2020, theorem := unverified,
      locator := "Section 2.3 (call-bounded port-model analogue, not Theorem 3)" }
  ]
  theorems := [
    advantage_compose,
    EmulatesDummyWithin.compose,
    EmulatesWithin.compose,
    Emulates.compose,
    Realizes.compose,
    Realizes.compose_trans
  ]
  scope := "Proves single-subroutine composition and transitivity in this library's \
    static-corruption, call-bounded pull-port UC model (where participants have bounded oracle \
    call counts and unbounded local computation, rather than Canetti's PPT ITM model)."
  review := .recorded

register_result "uc-single-session-adaptive-snapshot-composition" where
  title := "Single-session adaptive UC composition in the snapshot corruption model"
  topic := "cryptography"
  sources := [
    { paper := Canetti2020, theorem := unverified, locator := unverified }
  ]
  theorems := [
    adaptiveAdvantage_compose_dummy_le_at,
    adaptiveAdvantage_compose_of_corruptSync,
    AdaptiveEmulatesDummyWithin.compose,
    AdaptiveEmulatesWithin.compose,
    AdaptiveEmulates.compose
  ]
  scope := "Proves single-subroutine composition for call-bounded snapshot adaptive UC emulation \
    (machines with bounded oracle call counts and caller-supplied view snapshots, not Canetti's \
    PPT ITMs or write-once storage): only `adaptiveAdvantage_compose_of_corruptSync` assumes \
    `CorruptSync`, whereas the three main composition theorems (`AdaptiveEmulatesDummyWithin`, \
    `AdaptiveEmulatesWithin`, `AdaptiveEmulates`) avoid `CorruptSync` via status-checked \
    absorption and require `ViewStableOnCorrupt` on `ρ, π, φ` (vacuous for `.erasing`)."
  review := .recorded

register_result "uc-static-emulation-from-adaptive-snapshot-emulation" where
  title := "Static UC emulation from adaptive emulation in the snapshot corruption router"
  topic := "cryptography"
  sources := [
    { paper := Canetti2020, theorem := unverified, locator := unverified }
  ]
  theorems := [
    adaptiveExec_static_eq_adaptive_clampStatic,
    AdaptiveEmulatesWithin.static_of_adaptive,
    AdaptiveEmulates.static_of_adaptive
  ]
  scope := "Library-original result in the call-bounded snapshot model (not a theorem of Canetti \
    2020): derives snapshot `.static`-mode emulation (which is distinct from ordinary static \
    `UC.Emulates` and still returns corruption reports for `i ∈ A.initial κ`) from `.adaptive`-\
    mode emulation by clamping adversaries and checking post-execution corruption sets via \
    `.status` (shifting environment query budgets by `+ 1`)."
  review := .recorded

register_result "uc-static-vs-adaptive-erasing-separation" where
  title := "Static-vs-adaptive UC emulation separation for erasing protocols"
  topic := "cryptography"
  sources := [
    { paper := Canetti2020, theorem := unverified, locator := unverified }
  ]
  theorems := [
    adaptiveEmulatesWithin_static_sep,
    adaptiveEmulates_static_sep,
    adaptiveAdvantage_sepAdapt_eq_half,
    not_adaptiveEmulatesWithin_sepAdapt,
    not_adaptiveEmulates_sepAdapt
  ]
  scope := "Library-original separation in the call-bounded snapshot UC model (not a theorem of \
    Canetti 2020): constructs a 1-party `.erasing` protocol pair that achieves `0`-error static \
    emulation yet suffers exact adaptive distinguishing advantage `1 / 2` against a 3-call \
    environment."
  review := .recorded

register_result "uc-crs-dual-mode-ddh-commitment-realization" where
  title := "Computational word-port UC realization of dual-mode DDH commitment in F_crs-hybrid"
  topic := "cryptography"
  sources := [
    { paper := CanettiFischlin2001, theorem := unverified, locator := unverified },
    { paper := Canetti2020, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := unverified, locator := unverified }
  ]
  theorems := [
    isPPT_fixedCRSRun,
    crsCommitDummyWitness_of_ddh,
    crsCommitWitness_of_ddh,
    crsCommit_emulatesOn_admissible_of_ddh
  ]
  scope := "Certifies the DDH distinguisher and proves `Computational.EmulatesOn` for the \
    single-session two-party `fcrs`-hybrid dual-mode DDH commitment against `fcom` under DDH in \
    this library's static-corruption, pull-based, uniform strict-PPT word-port UC model."
  review := .recorded

register_result "uc-local-ro-bit-commitment-realization" where
  title := "Statistical call-bounded UC realization of bit commitment in the local RO hybrid"
  topic := "cryptography"
  sources := [
    { paper := CanettiFischlin2001, theorem := unverified, locator := unverified },
    { paper := CanettiDPW2007, theorem := unverified, locator := unverified },
    { paper := Canetti2020, theorem := unverified, locator := unverified }
  ]
  theorems := [
    advantage_roCommitSim_le,
    emulatesDummyWithin_roCommit,
    realizesWithin_roCommit,
    realizes_roCommit
  ]
  scope := "Assembles all four static corruption cases to prove statistical call-bounded UC \
    realization of `fcom` by the hash-commitment protocol `h = H(b, r)` in the local \
    `F_ro`-hybrid pull-port model (positive counterpart to plain-model impossibility)."
  review := .recorded

register_result "uc-pvw-dual-mode-ddh-ot-realization" where
  title := "Computational word-port UC realization of dual-mode DDH 1-out-of-2 OT in F_crs"
  topic := "cryptography"
  sources := [
    { paper := PeikertVaikuntanathanWaters2008, theorem := unverified, locator := unverified },
    { paper := Canetti2020, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := unverified, locator := unverified }
  ]
  theorems := [
    isPPT_pvwDDHDistinguisherSampled,
    pvwOTDummyWitness_of_ddh,
    pvwOTWitness_of_ddh,
    pvwOT_emulatesOn_admissible_of_ddh
  ]
  scope := "Certifies the fair-coin DDH distinguisher and proves `Computational.EmulatesOn` for a \
    shifted-key PVW-style dual-mode DDH 1-out-of-2 OT protocol against `fot Bool` in the \
    single-session `fcrs`-hybrid uniform strict-PPT word-port UC model."
  review := .recorded

register_result "uc-unconditional-string-ot-from-bit-ot" where
  title := "Unconditional statistical UC realization of fixed-length string OT from bit OT"
  topic := "cryptography"
  sources := [
    { paper := BrassardCrepeauRobert1987, theorem := unverified, locator := unverified },
    { paper := Crepeau1988, theorem := unverified, locator := unverified },
    { paper := Canetti2020, theorem := unverified, locator := unverified }
  ]
  theorems := [
    eval_exec_stringOT_dummy_eq_of_not_corruptReceiver,
    advantage_stringOT_dummy_le,
    realizesWithin_stringOT,
    realizes_stringOT,
    eval_exec_stringOTHonestEnv
  ]
  scope := "Proves exact `0`-error simulation for `C ≠ {1}`, `2^{-(κ + 1)}` statistical \
    simulation for corrupted receiver `C = {1}`, honest-run completeness, and unconditional \
    asymptotic UC realization of `fotFixedLen len` from `fot Bool` in the call-bounded pull-port \
    model."
  review := .recorded

register_result "uc-pke-realization-from-ind-cca2-and-cramer-shoup" where
  title := "Admissible-tester word-port UC realization of F_pke from IND-CCA2 and Cramer–Shoup"
  topic := "cryptography"
  sources := [
    { paper := CramerShoup1998, theorem := unverified, locator := unverified },
    { paper := CramerShoup2003, theorem := unverified, locator := unverified },
    { paper := Canetti2020, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := unverified, locator := unverified }
  ]
  theorems := [
    witness_pkeProtocol,
    emulatesOn_pkeProtocol_admissibleTesters,
    emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters,
    emulatesOn_cramerShoup_admissibleTesters
  ]
  scope := "Proves admissible-tester computational word-port UC emulation of single-session \
    pull-port `fpke` from a perfectly correct strict-PPT IND-CCA2 `WordPKEScheme` with PPT \
    leakage, and instantiates it with Cramer–Shoup (assuming full collision resistance on \
    well-formed inputs plus DDH on a deterministic poly-time group selector `d`). Uses sealed-key \
    corruption for `0 ∈ C` (corrupted decryptor neither learns `sk`/coins nor chooses `pk`) and \
    simulator-dependent tester class `PKEReplyFit` for `0 ∉ C`."
  review := .recorded

register_result "uc-unconditional-homomorphic-commitment-and-and-from-bit-ot" where
  title := "Unconditional statistical UC realizations of fHCom, fHCom2, and fHComAnd from bit OT"
  topic := "cryptography"
  sources := [
    { paper := BrassardCrepeauRobert1987, theorem := unverified, locator := unverified },
    { paper := Crepeau1988, theorem := unverified, locator := unverified },
    { paper := CanettiFischlin2001, theorem := unverified, locator := unverified },
    { paper := Canetti2020, theorem := unverified, locator := unverified }
  ]
  theorems := [
    realizes_hCom_of_fotFixedLen,
    realizes_hCom2_of_fotFixedLen,
    realizes_hCom_of_fot,
    realizes_hCom2_of_fot,
    realizes_hComAnd_of_fot
  ]
  scope := "Composes unidirectional string-OT homomorphic commitment, party-swap symmetry, \
    two-session routing, string OT from bit OT, and committed-AND to realize `fHCom`, `fHCom2`, \
    and `fHComAnd` unconditionally in the call-bounded static-corruption pull-port UC model (no \
    PPT ITM claim). Bit-OT realizations require `PolynomiallyBounded cap`, pairwise bidirectional \
    bit OT (no unidirectional OT reversal), and authenticated-channel outer wire guards."
  review := .recorded

register_result "uc-joint-state-signatures-computational-emulation" where
  title := "Computational word-port UC emulation of multi-session signatures via joint state"
  topic := "cryptography"
  sources := [
    { paper := CanettiRabin2003, theorem := unverified, locator := unverified },
    { paper := Canetti2020, theorem := unverified, locator := unverified }
  ]
  theorems := [
    isPPT_compSim_jucSigSim,
    jucSig_dummy_witness,
    jucSig_admissible_witness,
    jucSig_emulatesOn_admissible
  ]
  scope := "Certifies strict polynomial-time composition of `jucSigSim m` (for fixed `m ≥ 1`) with \
    adversaries satisfying `JucSigAdversaryAdmissible` and proves zero-assumption, identical-\
    distribution `Computational.EmulatesOn` realization of `fsig.multiSession (Fin m)` by \
    `jucSigProtocol m` in the word-port UC model."
  review := .recorded

register_result "uc-dolev-strong-exact-zero-error-broadcast-realization" where
  title := "Exact 0-error UC realization of broadcast by fsyncSig-hybrid Dolev–Strong"
  topic := "cryptography"
  sources := [
    { paper := DolevStrong1983, theorem := unverified,
      locator := "Section 4, printed pp. 662–663 (UC adaptation of Theorem 3)" },
    { paper := Canetti2020, theorem := unverified, locator := unverified }
  ]
  theorems := [
    DolevStrong.dsSim_polyBounded,
    DolevStrong.eval_exec_dolevStrong_eq_ideal,
    DolevStrong.emulatesDummyWithin_dolevStrong,
    DolevStrong.realizesWithin_dolevStrong,
    DolevStrong.realizes_dolevStrong
  ]
  scope := "Proves exact `0`-error execution equality and unrestricted dishonest-majority (`t = n \
    - 1`, simulator call budget `2`) call-bounded statistical UC realization of `fbc n sender M` \
    by the uncapped `dsProtocol` over the library-novel `fsyncSig` hybrid, omitting Theorem 3's \
    two-value relay cap, message deduplication, and `O(n²)` communication bound, and leaving \
    local computation unbounded."
  review := .recorded

register_result "uc-malicious-gmw-word-port-realization-of-fsfe" where
  title := "Fixed-circuit word-port UC realization of F_sfe by fAuthGMW-hybrid malicious GMW"
  topic := "cryptography"
  sources := [
    { paper := Goldreich2004, theorem := unverified, locator := unverified },
    { paper := Canetti2020, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := unverified, locator := unverified }
  ]
  theorems := [
    exec_maliciousGMWAuthBounded_eq,
    maliciousGMWAuth_emulatesOn,
    maliciousGMWAuthBounded_emulatesOn,
    maliciousGMWAuth_emulatesOn_execCut,
    isPPT_ideal_exec_maliciousGMWAuth,
    isPPT_real_exec_maliciousGMWAuth
  ]
  scope := "Pairs exact zero-error simulation with uniform strict-PPT certificates to prove \
    word-port UC realization (`Computational.EmulatesOn`, including `ExecCap`-hardened target \
    profiles) of `fsfe` in the ideal `fAuthGMW` hybrid for each fixed Boolean circuit `(n, wIn, \
    wOut, C)` (non-uniform across circuit sizes)."
  review := .recorded

end
