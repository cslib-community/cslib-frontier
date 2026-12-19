/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.Commitment.BDLOP.Binding
import CslibFrontier.Crypto.Computational.Commitment.BDLOP.Hiding
import CslibFrontier.Crypto.Computational.GPVSignature.Security
import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Bootstrapping
import CslibFrontier.Crypto.Computational.Homomorphic.GSW.FullyHomomorphic
import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Security
import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Bootstrapping
import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
import CslibFrontier.Crypto.Computational.LWE.ModulusSwitch
import CslibFrontier.Crypto.Computational.LWE.NormalForm
import CslibFrontier.Crypto.Computational.LWE.Regev.Security
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.WorstCase
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Basic
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity
import CslibFrontier.Crypto.Computational.LWR.PRF
import CslibFrontier.Crypto.Computational.RLWE.BFV
import CslibFrontier.Crypto.Computational.RLWE.BGV
import CslibFrontier.Crypto.Computational.RLWE.CKKS
import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision
import CslibFrontier.Crypto.Computational.RLWE.TFHE
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
import CslibFrontier.Crypto.Protocols.Labrador.Protocol
import CslibFrontier.Crypto.Protocols.PIR.Computational.LWE
import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA

/-!
# Collected results: Lattice cryptography and FHE atlas

Result registry entries covering LWE/Ring-LWE/LWR foundations and reductions, lattice trapdoors,
Regev/Dual-Regev/Micciancio–Peikert encryption, GSW/Gentry/BFV/BGV/CKKS/TFHE/Threshold FHE,
BDLOP commitments, GPV signatures, LaBRADOR folding, and LWE/SimplePIR computational PIR.
-/

register_result "gsw-serialized-ind-cpa-from-lwe" where
  title := "Serialized GSW encryption achieves IND-CPA security from Decision LWE"
  topic := "cryptography"
  sources := [
    { paper := GentrySahaiWaters2013,
      theorem := unverified,
      locator := "Sections 3.1–3.4" }
  ]
  theorems := [
    Cslib.Crypto.Homomorphic.GSW.Parameters.indCPA,
    Cslib.Crypto.Homomorphic.GSW.DepthParameters.indCPA
  ]
  review := .recorded
  scope := "Proves unconditional statistical hiding under a uniform public matrix and single-\
    challenge IND-CPA security against uniform classical strict-PPT adversaries for the actual \
    serialized GSW algorithms under DecisionLWE with centered-binomial error, for both general \
    Parameters and the logarithmic-depth family DepthParameters (modulus 2^(16384 * t^2) with \
    t = 1 + ⌈log₂(λ + 2)⌉). Does not assert circular security or worst-case lattice reductions."

section
open Cslib.Crypto.Homomorphic.GSW.DepthParameters

register_result "gsw-bootstrappable-leveled-and-fhe" where
  title := "GSW decryption circuits yield bootstrappability, leveled FHE, and circular-secure FHE"
  topic := "cryptography"
  sources := [
    { paper := Gentry2009,
      theorem := "Definitions 1–5 and Theorems 3–4",
      locator := "Section 2" },
    { paper := GentrySahaiWaters2013,
      theorem := unverified,
      locator := "Sections 3.1–3.4" }
  ]
  theorems := [
    bootstrappable,
    exists_leveled_of_decisionLWE,
    fullyHomomorphic_of_decisionLWE_of_circularSecure
  ]
  review := .recorded
  scope := "Constructs uniformly polynomial-time-generated logarithmic-depth GSW decryption \
    circuits fitting DepthParameters.depthBudget (including two-copy NAND augmentation), certifies \
    Scheme.Bootstrappable, and instantiates Gentry's bootstrapping to obtain leveled FHE under \
    DecisionLWE alone (exists_leveled_of_decisionLWE) and full fixed-key FHE under DecisionLWE \
    plus Encryption.CircularSecure (fullyHomomorphic_of_decisionLWE_of_circularSecure)."

end

register_result "gentry-leveled-homomorphic-bootstrapping" where
  title := "Gentry acyclic leveled homomorphic encryption from any bootstrappable scheme"
  topic := "cryptography"
  sources := [
    { paper := Gentry2009,
      theorem := "Theorems 3 and 4",
      locator := "Sections 1.1 and 2" },
    { paper := GentryHaleviVaikuntanathan2010,
      theorem := unverified,
      locator := unverified },
    { paper := AroraBarak09,
      theorem := unverified,
      locator := "Section 6.1" }
  ]
  theorems := [
    Cslib.Crypto.Homomorphic.Leveled.correct_fixedWidth_indCPA,
    Cslib.Crypto.Homomorphic.Leveled.exists_scheme_of_polynomiallyBounded,
    Cslib.Crypto.Homomorphic.Leveled.schemeFamily_spec
  ]
  review := .recorded
  scope := "Given any correct, fixed-width, bootstrappable, IND-CPA homomorphic scheme E with \
    decryption circuits D, proves correctness for all Boolean circuits within any polynomially \
    bounded depth budget, budget-independent ciphertext/key widths, uniform native polynomial-time \
    efficiency, compact decryption circuits, and IND-CPA security via acyclic key chains."

register_result "gentry-fixed-key-circular-fhe-bootstrapping" where
  title := "Fixed-key fully homomorphic encryption from a circular-secure bootstrappable scheme"
  topic := "cryptography"
  sources := [
    { paper := Gentry2009,
      theorem := "Self-loop FHE construction",
      locator := "Section 2" },
    { paper := BonehHaleviHamburgOstrovsky2008,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Homomorphic.FixedKey.fullyHomomorphic
  ]
  review := .recorded
  scope := "Conditional self-loop bootstrapping theorem: from any correct, fixed-width, \
    bootstrappable, IND-CPA, and Encryption.CircularSecure base scheme E with decryption circuits \
    D, constructs a single fixed-key scheme supporting arbitrary finite Boolean circuits with \
    perfect correctness, unchanged polynomial widths, uniform native efficiency, and IND-CPA \
    security. No circuit privacy is asserted."

register_result "regev-pke-ind-cpa-and-lor-cpa-from-lwe" where
  title := "Serialized Regev public-key encryption achieves IND-CPA and adaptive LoR-CPA from LWE"
  topic := "cryptography"
  sources := [
    { paper := Regev2009,
      theorem := unverified,
      locator := "Section 5" },
    { paper := Peikert2016,
      theorem := unverified,
      locator := "Section 5.2.1" }
  ]
  theorems := [
    Cslib.Crypto.Regev.advantage_game_le,
    Cslib.Crypto.Regev.indCPA_of_decisionLWE,
    Cslib.Crypto.Regev.lorGameSerialized_advantage_le,
    Cslib.Crypto.Regev.lorIndCPA_of_decisionLWE
  ]
  review := .recorded
  scope := "For the serialized binary Regev encryption algorithms over modulus 2^w with leftover-\
    hash margin (n + 1) * w + 2 * λ ≤ m, proves concrete and asymptotic single-challenge IND-CPA \
    (loss 2 plus leftover-hash term √(2^((n+1)*w) / 2^m)) and adaptive Q-query left-or-right \
    IND-CPA security from DecisionLWE via certified uniform strict-PPT reductions."

register_result "dual-regev-pke-ind-cpa-from-lwe" where
  title := "Serialized Dual-Regev public-key encryption achieves IND-CPA security from LWE"
  topic := "cryptography"
  sources := [
    { paper := GentryPeikertVaikuntanathan2008,
      theorem := unverified,
      locator := "Section 7.1" },
    { paper := Peikert2016,
      theorem := unverified,
      locator := "Section 5.2.2" }
  ]
  theorems := [
    Cslib.Crypto.DualRegev.advantage_game_le,
    Cslib.Crypto.DualRegev.indCPA_of_decisionLWE
  ]
  review := .recorded
  scope := "Serializes Dual-Regev public keys (A, u) and ciphertexts (b, c₀) modulo 2^w and \
    reduces single-challenge IND-CPA security against uniform strict-PPT adversaries to (m + 1)-\
    sample DecisionLWE with centered-binomial noise, losing at most √(2^(w*n) / 2^m) from key \
    regularity plus twice the DecisionLWE advantage."

register_result "prime-lwe-normal-form-reductions" where
  title := "Normal-form decision and search reductions for prime-modulus LWE"
  topic := "cryptography"
  sources := [
    { paper := Peikert2016,
      theorem := "Normal form paragraph",
      locator := "Feb. 17, 2016 author PDF, Section 4.2.1, printed p. 23" },
    { paper := Regev2009,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.PrimeLWE.advantage_errorSecret_le_four_mul_normalDecisionReduction,
    Cslib.Crypto.PrimeLWE.decisionNormalForm_of_primeDecisionLWE,
    Cslib.Crypto.PrimeLWE.succProbability_searchGameErrorSecret_le_four_mul_normalSearchReduction,
    Cslib.Crypto.PrimeLWE.searchNormalForm_of_primeSearchLWE
  ]
  review := .recorded
  scope := "Certified uniform strict-PPT leading-block Gauss–Jordan reductions showing that \
    error-secret (normal-form) prime-modulus decision and search LWE with m samples reduce to \
    uniform-secret prime-modulus LWE with n + m samples, losing at most a constant factor of 4 \
    from the probability ≥ 1/4 that a uniform n × n matrix over ZMod q is invertible."

register_result "prime-lwe-certified-search-to-decision" where
  title := "Certified PPT average-case search-to-decision reduction for prime-modulus LWE"
  topic := "cryptography"
  sources := [
    { paper := Regev2009,
      theorem := "Lemma 4.2 (average-case step)",
      locator := "May 2, 2009 author PDF, p. 31" }
  ]
  theorems := [
    Cslib.Crypto.PrimeLWE.searchToDecisionWord,
    Cslib.Crypto.PrimeLWE.primeDecisionLWE_of_primeSearchLWE
  ]
  review := .recorded
  scope := "Average-case prime-modulus LWE search-to-decision step via the certified uniform \
    strict-PPT word reduction reduceSearchToDecisionWord using coordinate shifts, secret \
    rerandomization, approximate modular sampling, and empirical argmax selection (under the \
    library-novel PrimeSearchLWE / PrimeDecisionLWE assumptions). Concrete bound \
    searchToDecisionWord combines Hoeffding concentration with modular-sampling TV error."

register_result "prime-lwe-worst-case-search-to-decision" where
  title := "Classical prime-modulus LWE good-secret amplification and worst-case search-to-decision"
  topic := "cryptography"
  sources := [
    { paper := Regev2009,
      theorem := "Lemmas 4.1 and 4.2 (classical prime-modulus step)",
      locator := "Section 4, pp. 30–31" }
  ]
  theorems := [
    Cslib.Crypto.PrimeLWE.exists_worstCaseSearchSolver_of_not_primeDecisionLWE,
    Cslib.Crypto.PrimeLWE.primeDecisionLWE_of_worstCaseSearch
  ]
  review := .recorded
  scope := "Classical prime-modulus search-to-decision step deriving the library-novel \
    PrimeDecisionLWE from worst-case-secret prime-modulus LWE search hardness (via Markov \
    good-secret density, distinguisher amplification, and rerandomized certified strict-PPT word \
    search solvers). Does not include Regev's quantum GapSVP/SIVP reduction."

register_result "lwe-distributional-modulus-dimension-switching" where
  title := "Exact distributional modulus-dimension switching for continuous and rounded LWE"
  topic := "cryptography"
  sources := [
    { paper := Regev2009,
      theorem := unverified,
      locator := "Corollary 3.10 and Section 4 (background)" }
  ]
  theorems := [
    Cslib.Crypto.LWE.ModulusSwitch.tvDist_bind_switchMeasure_unif_le,
    Cslib.Crypto.LWE.ModulusSwitch.tvDist_bind_switchMeasure_lwe_le,
    Cslib.Crypto.LWE.ModulusSwitch.closeTo_iid_switchRoundedPMF_unif,
    Cslib.Crypto.LWE.ModulusSwitch.closeTo_iid_switchRoundedPMF_lwe
  ]
  review := .recorded
  scope := "Noncomputable distributional intermediate steps (after Brakerski–Langlois–Peikert–\
    Regev–Stehlé STOC 2013 Section 3, Lemma 3.5 and Corollary 3.2): proves total-variation and \
    CloseTo bounds for switching continuous torus LWE and i.i.d. rounded-Gaussian discrete LWE \
    samples across moduli (q, q') and dimensions (n, n') above the smoothing parameter of the \
    switching and grid lattices."

register_result "micciancio-peikert-gadget-trapdoor-inversion" where
  title := "Micciancio–Peikert gadget trapdoor matrices, syndrome lifting, and LWE inversion"
  topic := "cryptography"
  sources := [
    { paper := MicciancioPeikert2012,
      theorem := "Definition 5.2, Algorithms 1–2, and Theorem 5.4 (deterministic part)",
      locator := "IACR ePrint 2011/501, Section 5" }
  ]
  theorems := [
    Cslib.Crypto.LWE.Trapdoor.taggedMatrix_mul_trapdoorTransform,
    Cslib.Crypto.LWE.Trapdoor.taggedMatrix_mulVec_invertSyndrome,
    Cslib.Crypto.LWE.Trapdoor.invertLWESecret_trapdoorLWE,
    Cslib.Crypto.LWE.Trapdoor.invertLWE_trapdoorLWE,
    Cslib.Crypto.LWE.Trapdoor.invertLWE_trapdoorLWE_of_norm_bound,
    Cslib.Crypto.LWE.Trapdoor.eval_genTrapIdeal_eq_uniform
  ]
  review := .recorded
  scope := "Formalizes Micciancio–Peikert H-tag G-trapdoors A = [Abar | H * G - Abar * R] over \
    ZMod (2^w), exact syndrome lifting A * [R; I] = H * G, deterministic LWE secret and error \
    inversion under explicit norm bounds (invertLWE_trapdoorLWE_of_norm_bound), and exact \
    uniformity of the idealized trapdoor matrix distribution genTrapIdeal."

register_result "micciancio-peikert-trapdoor-lhl-regularity" where
  title := "Leftover-hash statistical regularity for Micciancio–Peikert gadget trapdoors"
  topic := "cryptography"
  sources := [
    { paper := MicciancioPeikert2012,
      theorem := "Algorithm 1 regularity",
      locator := "IACR ePrint 2011/501, Section 5.2" },
    { paper := GentrySahaiWaters2013,
      theorem := unverified,
      locator := "Section 3.2" }
  ]
  theorems := [
    Cslib.Crypto.LWE.Trapdoor.closeTo_mul_binaryTrapdoor_uniform,
    Cslib.Crypto.LWE.Trapdoor.closeTo_mul_sampleTrapdoorMatrix_uniform,
    Cslib.Crypto.LWE.Trapdoor.closeTo_genTrap_fst_uniform,
    Cslib.Crypto.LWE.Trapdoor.negligible_lhlBound
  ]
  review := .recorded
  scope := "Proves concrete CloseTo statistical regularity within lhlBound n mbar w = \
    (n * w) * √(2^(w*n) / 2^mbar) / 2 for (Abar, Abar * R) modulo 2^w when R has independent \
    uniform binary or centered-binomial (1 ≤ η) entries, showing genTrap's public matrix is \
    statistically close to uniform (and negligible under negligible_lhlBound)."

register_result "micciancio-peikert-gaussian-free-cca2-step" where
  title := "Gaussian-free Micciancio–Peikert trapdoor PKE selective-tag weak CCA and IND-CCA2 \
    steps"
  topic := "cryptography"
  sources := [
    { paper := MicciancioPeikert2012,
      theorem := "Lemma 6.2 and Theorem 6.3 (Gaussian-free step)",
      locator := "IACR ePrint 2011/501, Section 6.3, pp. 34–37" },
    { paper := CanettiHaleviKatz2004,
      theorem := "Theorem 1",
      locator := "IACR ePrint 2003/182, Section 3" },
    { paper := Kiltz2006,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.MP12.mp12_correct,
    Cslib.Crypto.Protocols.MP12.mp12_cca2_correct,
    Cslib.Crypto.Protocols.MP12.mp12_selTagAdvantage_le,
    Cslib.Crypto.Protocols.MP12.mp12_cca2Advantage_le
  ]
  review := .recorded
  scope := "Concrete intermediate steps for a Gaussian-free Dual-Regev-style variant of \
    Micciancio–Peikert trapdoor encryption over q = 2^w using FRD tags, bounded integer-interval \
    smudging (BoxSmudging), and the CHK/Kiltz tag-PKE transform. Proves decryption correctness \
    and concrete selective-tag weak CCA and IND-CCA2 advantage bounds without Gaussians."

register_result "power-of-two-rlwe-search-to-decision-concrete" where
  title := "Concrete PMF search-to-decision reduction for power-of-two cyclotomic Ring-LWE"
  topic := "cryptography"
  sources := [
    { paper := LyubashevskyPeikertRegev2010,
      theorem := unverified,
      locator := unverified },
    { paper := LyubashevskyPeikertRegev2013,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.RLWE.rlwe_searchToDecision_concrete,
    Cslib.Crypto.RLWE.rlwe_searchToDecision_uniform_concrete
  ]
  review := .recorded
  scope := "Intermediate idealized PMF/ProbComp search-to-decision reduction for power-of-two \
    cyclotomic Ring-LWE over Negacyclic (ZMod q) (2^m) at prime splitting moduli \
    q ≡ 1 (mod 2 * 2^m) with Galois-invariant coordinatewise error distributions, using CRT \
    single-slot hybrids and odd Galois automorphisms (no asymptotic PPT word wrapper here)."

register_result "bfv-scale-invariant-rlwe-fhe" where
  title := "BFV scale-invariant Ring-LWE homomorphic multiplication, relinearization, and security"
  topic := "cryptography"
  sources := [
    { paper := Brakerski2012,
      theorem := unverified,
      locator := unverified },
    { paper := FanVercauteren2012,
      theorem := unverified,
      locator := unverified },
    { paper := LyubashevskyPeikertRegev2010,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.RLWE.BFV.decrypt_mul,
    Cslib.Crypto.RLWE.BFV.oneTime_advantage_le,
    Cslib.Crypto.RLWE.BFV.oneTime_indistinguishable_of_moduleLWE,
    Cslib.Crypto.RLWE.BFV.relin_oneTime_indistinguishable_of_circularSecure
  ]
  review := .recorded
  scope := "Formalizes BFV over Negacyclic (ZMod q) d: rounded integer tensor multiplication and \
    unscaled relinearization correctness with closed-form ℓ_∞ noise bounds (decrypt_mul), \
    single-ciphertext fixed-two-message symmetric confidentiality (not full IND-CPA) from \
    Module-LWE (oneTime_indistinguishable_of_moduleLWE), and relinearization-key one-time \
    indistinguishability under the library-novel BFV.CircularSecure assumption."

register_result "bgv-leveled-evaluation-and-confidentiality" where
  title := "BGV leveled homomorphic evaluation and fixed-message confidentiality"
  topic := "cryptography"
  sources := [
    { paper := BrakerskiGentryVaikuntanathan2014,
      theorem := unverified,
      locator := unverified },
    { paper := GentryHaleviSmart2012,
      theorem := unverified,
      locator := unverified },
    { paper := LyubashevskyPeikertRegev2010,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.RLWE.BGV.modSwitch_correct,
    Cslib.Crypto.RLWE.BGV.leveledEval_correct_of_chain,
    Cslib.Crypto.RLWE.BGV.fixedMessage_of_moduleLWE,
    Cslib.Crypto.RLWE.BGV.evalKey_fixedMessage_advantage_le,
    Cslib.Crypto.RLWE.BGV.evalKey_fixedMessage_of_circularSecure
  ]
  review := .recorded
  scope := "Formalizes Ring-LWE BGV over Z_q[X]/(X^d + 1): residue-preserving modulus switching, \
    conditional L-level circuit evaluation correctness along a descending modulus chain, single-\
    ciphertext fixed-two-message symmetric confidentiality (not full IND-CPA) from Module-LWE \
    (fixedMessage_of_moduleLWE), and evaluation-key confidentiality under the library-novel \
    BGV.CircularSecure assumption."

register_result "ckks-approximate-rlwe-fhe-and-bootstrapping" where
  title := "CKKS approximate Ring-LWE FHE, homomorphic-sine modular reduction, and confidentiality"
  topic := "cryptography"
  sources := [
    { paper := CheonKimKimSong2017,
      theorem := unverified,
      locator := unverified },
    { paper := CheonHanKimKimSong2018,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.RLWE.CKKS.approx_eval_error_le,
    Cslib.Crypto.RLWE.CKKS.bootstrap_modReduce_error_le,
    Cslib.Crypto.RLWE.CKKS.oneTime_advantage_le,
    Cslib.Crypto.RLWE.CKKS.oneTime_indistinguishable_of_moduleLWE
  ]
  review := .recorded
  scope := "Formalizes CKKS approximate homomorphic encryption over Negacyclic (ZMod q) (2^m): \
    leveled approximate evaluation error bounds (approx_eval_error_le), homomorphic-sine double-\
    angle modular-reduction bootstrapping error bound (bootstrap_modReduce_error_le), and single-\
    ciphertext fixed-two-message symmetric confidentiality (not full IND-CPA) from Module-LWE \
    (oneTime_indistinguishable_of_moduleLWE)."

register_result "tfhe-blind-rotation-and-programmable-bootstrapping" where
  title := "TFHE CMux blind rotation and programmable bootstrapping correctness"
  topic := "cryptography"
  sources := [
    { paper := ChillottiGamaGeorgievaIzabachene2016,
      theorem := unverified,
      locator := unverified },
    { paper := GentrySahaiWaters2013,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.RLWE.TFHE.phase_pbs,
    Cslib.Crypto.RLWE.TFHE.pbs_correct,
    Cslib.Crypto.RLWE.TFHE.pbs_correct_of_scaled,
    Cslib.Crypto.RLWE.TFHE.pbs_decode_correct
  ]
  review := .recorded
  scope := "Formalizes the algebraic TFHE programmable bootstrapping (PBS) pipeline over \
    Negacyclic (ZMod q) d: negacyclic LUT test polynomials, n-step RGSW CMux blind rotation with \
    additive external-product noise bounds, sample extraction, LWE key-switching and modulus \
    switching, and end-to-end exact PBS phase and decoding correctness (pbs_decode_correct)."

register_result "threshold-fhe-one-round-smudging-simulation" where
  title := "Unconditional statistical simulation for 1-round threshold BFV and BGV decryption"
  topic := "cryptography"
  sources := [
    { paper := AsharovJainLopezAltTromerVaikuntanathanWichs2012,
      theorem := unverified,
      locator := unverified },
    { paper := BonehGennaroGoldfederJainKimRasmussenSahai2018,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.RLWE.ThresholdFHE.partialDecrypt_multi_closeTo,
    Cslib.Crypto.RLWE.ThresholdFHE.bfv_partialDecrypt_sim_dist_le,
    Cslib.Crypto.RLWE.ThresholdFHE.bgv_partialDecrypt_sim_dist_le,
    Cslib.Crypto.RLWE.ThresholdFHE.replicated_partialDecrypt_multi_closeTo
  ]
  review := .recorded
  scope := "Information-theoretic (zero computational assumptions) statistical simulation of \
    1-round threshold partial decryption with polynomial noise smudging for both additive n-of-n \
    sharing and general monotone access structures (replicatedAccessScheme), covering single- and \
    shared-key Q-ciphertext transcripts with CloseTo bound ∑_k (d * B_e k) / (2 * B_sm + 1)."

register_result "lwr-key-homomorphic-rom-and-ggm-prf" where
  title := "LWR almost key-homomorphism, random-oracle PRF, and GGM PRF from Module-LWR"
  topic := "cryptography"
  sources := [
    { paper := BanerjeePeikertRosen2012,
      theorem := "Definition 3.1 and Eq. (1.6)",
      locator := "Sept. 29, 2011 version, p. 7 and Section 3, p. 11" },
    { paper := BonehLewiMontgomeryRaghunathan2013,
      theorem := unverified,
      locator := unverified },
    { paper := GGM1986,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.lwr_almostKeyHomomorphic,
    Cslib.Crypto.lwrRomWordPRF_advantage_le,
    Cslib.Crypto.lwrRomWordPRF_secure_of_decisionModuleLWRWith,
    Cslib.Crypto.lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR
  ]
  review := .recorded
  scope := "Proves LWR almost key-homomorphism (rounding discrepancy in {-1, 0, 1} mod p), \
    concrete and asymptotic ROM PRF security of F_s(x) = ⌊(p/q) · ⟨H(x), s⟩⌉ under \
    DecisionModuleLWRWith via a certified strict-PPT reduction, and standard-model GGM PRF \
    security under the library-novel FixedMatrixBinaryLWR assumption. BLMR '13 internal locators \
    unverified."

register_result "bdlop-commitment-relaxed-binding-msis" where
  title := "BDLOP lattice commitment relaxed-opening binding reduction to Hermite Module-SIS"
  topic := "cryptography"
  sources := [
    { paper := BaumDLOP2018,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.isPPT_bdlopBindingToHermiteSIS,
    Cslib.Crypto.bdlop_binding_succProbability_le_hermiteExperiment
  ]
  review := .recorded
  scope := "Reduces systematic-key relaxed-opening binding of BDLOP lattice commitments \
    (bdlopBindingExperiment) to ModuleSIS.hermiteExperiment via a certified uniform strict-PPT \
    solver bdlopBindingToHermiteSIS, bounding binding success by Hermite Module-SIS success plus \
    modular-sampling slack (l * k_s * d) / 2^prec."

register_result "bdlop-commitment-hiding-module-lwe" where
  title := "BDLOP lattice commitment computational hiding from Decision Module-LWE"
  topic := "cryptography"
  sources := [
    { paper := BaumDLOP2018,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.bdlop_hiding_advantage_le_moduleLWE,
    Cslib.Crypto.bdlop_hiding_indistinguishable_uniform,
    Cslib.Crypto.bdlop_hiding_indistinguishable
  ]
  review := .recorded
  scope := "Proves exact concrete game-equivalence hiding (bdlop_hiding_advantage_le_moduleLWE) \
    and asymptotic indistinguishability of systematic BDLOP commitments from uniform and between \
    any two polytime message families under DecisionModuleLWEWith via a certified uniform \
    strict-PPT word processor bdlopHidingWordProc."

register_result "gpv-salted-signature-ideal-tight-sis-reduction" where
  title := "Tight EUF-CMA to SIS reduction for idealized GPV salted hash-and-sign signatures"
  topic := "cryptography"
  sources := [
    { paper := GentryPeikertVaikuntanathan2008,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.GPVSignature.gpv_ideal_euf_cma_to_sis
  ]
  review := .recorded
  scope := "Distributional PMF/OracleComp tight reduction (without (q_h + 1) guessing loss) from \
    ROM EUF-CMA forgery against the idealized GPV salted hash-and-sign scheme gpvSigSchemeIdeal \
    to SIS for any (q_s, q_h)-call-bounded forger and short preimage distribution supported on \
    [-bound, bound]^m (non-trivial regime 2 * bound < 2^w). Idealized preimage-table signing is \
    not directly PPT-realizable at this layer."

register_result "labrador-one-round-coordinate-star-extraction" where
  title := "Generic 1-round LaBRADOR coordinate-star relaxed extraction and JL soundness"
  topic := "cryptography"
  sources := [
    { paper := BeullensSeiler2023,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Labrador.extractCRound_sound,
    Cslib.Crypto.Protocols.Labrador.collideFoldBundles_sound,
    Cslib.Crypto.Protocols.Labrador.omega_bad_fraction_le,
    Cslib.Crypto.Protocols.Labrador.psi_bad_fraction_le,
    Cslib.Crypto.Protocols.Labrador.finalizeJL_sound,
    Cslib.Crypto.Protocols.Labrador.jlFailure_prob_le
  ]
  review := .recorded
  scope := "Original explicit-constant 1-round relaxed extraction for the non-ZK LaBRADOR \
    folding step over any SplittingRingSpec (motivated by Beullens–Seiler CRYPTO 2023): extracts \
    r relaxed openings with r-independent norm factors from O(r²) CoordStar transcripts, extracts \
    explicit ℓ₂ Module-SIS collisions from colliding FoldBundles, and proves random-linear-\
    combination bad-set fraction and Johnson–Lindenstrauss norm-check failure bounds."

register_result "simplepir-lwe-block-matrix-single-server-cpir" where
  title := "LWE / SimplePIR 2D block-matrix single-server computational PIR"
  topic := "cryptography"
  sources := [
    { paper := HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023,
      theorem := unverified,
      locator := unverified },
    { paper := KushilevitzOstrovsky1997,
      theorem := unverified,
      locator := unverified },
    { paper := Regev2009,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PIR.Computational.isCorrect_lweBlockMatrixCPIR,
    Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_lweBlockMatrixCPIR,
    Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_lweBitMatrixCPIR,
    Cslib.Crypto.Protocols.PIR.Computational.simplePIROnline_correct
  ]
  review := .recorded
  scope := "Original formalization of stateless one-round 2D r × c block-matrix and bit-entry \
    single-server computational PIR over ZMod (2^w) from DecisionLWE with centered-binomial \
    noise, proving exact decryption correctness under explicit noise-margin bounds, chosen-index \
    computational privacy (isChosenIndexPrivate_lweBlockMatrixCPIR), and algebraic correctness \
    of the SimplePIR offline-hint / online-response split (simplePIROnline_correct)."
