/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.AggregateMAC.Security
import CslibFrontier.Crypto.Computational.CollisionResistant.GenericAttacks
import CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt
import CslibFrontier.Crypto.Computational.EvenMansour
import CslibFrontier.Crypto.Computational.GGM.Security
import CslibFrontier.Crypto.Computational.GoldreichLevin.Reduction
import CslibFrontier.Crypto.Computational.HardCore
import CslibFrontier.Crypto.Computational.OneWay.Amplification
import CslibFrontier.Crypto.Computational.OneWay.BPP
import CslibFrontier.Crypto.Computational.OneWay.NP
import CslibFrontier.Crypto.Computational.TargetCollisionResistant
import CslibFrontier.Crypto.Computational.WeakPRF
import CslibFrontier.Crypto.Primitives.BlockCipher.CBCMAC
import CslibFrontier.Crypto.Primitives.ChameleonHash.ProbComp
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PlainMD
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMD
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Sponge
import CslibFrontier.Crypto.Primitives.Hash.SpongeSecurity
import CslibFrontier.Crypto.Primitives.PRG.ModReduction
import CslibFrontier.Crypto.Primitives.PRP.StrongSwitching
import CslibFrontier.Crypto.Protocols.Cipher.EvenMansour
import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff
import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.CCAAttack
import CslibFrontier.Crypto.Protocols.MAC.CarterWegman
import CslibFrontier.Crypto.Protocols.MAC.CarterWegman.Instantiations

/-!
# Collected results: Symmetric cryptography atlas

Result registry entries covering symmetric authenticated encryption, pseudorandom functions and
permutations, block-cipher constructions, hash collision resistance and indifferentiability,
message authentication codes, pseudorandom generators, and one-way function foundations.
-/

register_result "cbc-mac-finite-urf-and-forgery-separations" where
  title := "CBC-MAC finite uniform-random-function bound and six structural forgery separations"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 6.3 (finite URF step)",
      locator := "v0.6, Section 6.4.1, printed pp. 226–229" },
    { paper := KatzLindell2020,
      theorem := "Claim 4.13 and Exercises 4.13–4.16",
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.cbcSmooth_of_prefixFree,
    Cslib.Crypto.abs_cbcUniformFunctionSuccess_sub_cbcIdealSuccess_le,
    Cslib.Crypto.cbcTwoToFourAttack_valid,
    Cslib.Crypto.cbcToThreeAttack_valid,
    Cslib.Crypto.cbcLeakedTagsAttack_valid,
    Cslib.Crypto.cbcRandomIVAttack_valid,
    Cslib.Crypto.cbcLengthSuffixAttack_valid,
    Cslib.Crypto.zeroPadAttack_valid
  ]
  review := .recorded
  scope := "Information-theoretic uniform-random-function step toward prefix-free CBC-MAC PRF \
    security over BitString n: proves (q, ℓ, q² ℓ² / (2 * 2^n))-smoothness for prefix-free \
    queries and bounds adaptive OracleComp distinguishers between uniform-block-function CBC-MAC \
    and an ideal random function by q² ℓ² / (2 * 2^n). Also constructs probability-1 forgery \
    separations when prefix-freeness, intermediate-tag hiding, fixed zero IV, length prepending, \
    or injective padding is violated. Interior Katz–Lindell numbering is unverified."

register_result "goldreich-levin-finite-inversion-reduction" where
  title := "Finite distributional Goldreich–Levin inversion reduction from seeded parity predictors"
  topic := "cryptography"
  sources := [
    { paper := GoldreichLevin1989,
      theorem := unverified,
      locator := unverified },
    { paper := Trevisan2009GL,
      theorem := unverified,
      locator := "CS276 Lecture 12" }
  ]
  theorems := [
    Cslib.Crypto.GoldreichLevin.checkCandidates_correct,
    Cslib.Crypto.GoldreichLevin.invert_success_ge,
    Cslib.Crypto.GoldreichLevin.invertSigned_success_ge
  ]
  review := .recorded
  scope := "Finite distributional Goldreich–Levin reduction over arbitrary decidable-equality \
    image types without injectivity: for any seeded parity predictor with average prediction \
    success at least 1/2 + ε (respectively absolute bias ε), reusing one private seed across \
    decoded candidates yields inversion success at least ε / 4 (invert_success_ge) and ε / 8 \
    with a random sign bit (invertSigned_success_ge) under the stated mask-count bounds. The \
    uniform PPT coin-tape wrapper lives in CslibFrontier.Crypto.Computational.GoldreichLevin."

register_result "mac-then-encrypt-cca-counterexample" where
  title := "MAC-then-Encrypt preserves IND-CPA but generically fails ciphertext integrity and \
    IND-CCA"
  topic := "cryptography"
  sources := [
    { paper := KatzLindell2020,
      theorem := unverified,
      locator := "3rd ed., Section 5.2" },
    { paper := BonehShoup2023,
      theorem := unverified,
      locator := "v0.6, Section 9.4.1" }
  ]
  theorems := [
    Cslib.Crypto.indcpa_macThenEncrypt,
    Cslib.Crypto.not_ciphertextIntegrity_macThenEncrypt_extendCipher,
    Cslib.Crypto.not_indcca_macThenEncrypt_extendCipher,
    Cslib.Crypto.macThenEncrypt_extendCipher_counterexample,
    Cslib.Crypto.PseudorandomFunction.prfMacThenEncryptExtend_counterexample
  ]
  review := .recorded
  scope := "Given a SymmetricCipher E, a MACScheme M with M.msgLen n = n, and a strictly monotone \
    polytime length schedule ptLen matching encoded (msg, tag) pairs, macThenEncrypt preserves \
    INDCPA (indcpa_macThenEncrypt). Extending any IND-CPA cipher via extendCipher (appending a \
    trailing ignored false bit) preserves INDCPA while allowing a 1-query uniform oracle-PPT \
    adversary flipping the trailing bit to break CiphertextIntegrity with probability 1 and a \
    2-query uniform oracle-PPT adversary to break INDCCA with advantage 1 (for n ≥ 1); \
    prfMacThenEncryptExtend_counterexample witnesses joint non-vacuity from any PRF."

register_result "ggm-prf-from-prg" where
  title := "Goldreich–Goldwasser–Micali adaptive PRF construction from a pseudorandom generator"
  topic := "cryptography"
  sources := [
    { paper := GGM1986,
      theorem := "Theorem 3",
      locator := "Sections 3.2–3.3" }
  ]
  theorems := [
    Cslib.Crypto.GGM.pseudorandomFunction_of_indistinguishable,
    Cslib.Crypto.PseudorandomGenerator.ggm,
    Cslib.Crypto.PseudorandomGenerator.exists_pseudorandomFunction
  ]
  review := .recorded
  scope := "For any efficiently computable length-doubling generator (or any uniform \
    PseudorandomGenerator with stretch ≥ 2n, truncating surplus bits to two labels), the GGM \
    binary tree evaluator GGM.eval is a PseudorandomFunction against adaptive uniform strict \
    oracle-PPT distinguishers. PseudorandomGenerator.exists_pseudorandomFunction removes the \
    doubling assumption using polynomial-stretch PRG iteration."

register_result "weak-prf-separation" where
  title := "PRFs are weak PRFs, and zero-patching separates weak PRFs from adaptive PRFs and MACs"
  topic := "cryptography"
  sources := [
    { paper := KatzLindell2020,
      theorem := "Exercise 3.28 and Exercise 4.9",
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.PseudorandomFunction.weakPseudorandomFunction,
    Cslib.Crypto.WeakPseudorandomFunction.zeroPatch,
    Cslib.Crypto.PseudorandomFunction.exists_weak_not_pseudorandom,
    Cslib.Crypto.PseudorandomFunction.exists_weak_not_eufCma_prfMAC
  ]
  review := .recorded
  scope := "A WeakPseudorandomFunction receives uniformly sampled inputs and outputs from its \
    oracle rather than adversary-chosen queries. Every uniform PseudorandomFunction is a weak PRF. \
    Patching a family on the all-zero input (zeroPatch) moves the weak real game by at most \
    Q / 2^n, preserving WeakPseudorandomFunction while allowing a 0-query forgery against prfMAC \
    and distinguishing from an adaptive PRF. Exact textbook page locators are unverified."

register_result "even-mansour-word-prp-security" where
  title := "Word-level two-key and single-key Even–Mansour ideal-permutation PRP security"
  topic := "cryptography"
  sources := [
    { paper := EvenMansour1997,
      theorem := unverified,
      locator := unverified },
    { paper := BonehShoup2023,
      theorem := "Theorem 4.14",
      locator := "v0.6, Section 4.7, printed p. 159" },
    { paper := DunkelmanKellerShamir2012,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.advantage_evenMansourWordRealGame_evenMansourWordIdealGame_le,
    Cslib.Crypto.advantage_singleKeyEvenMansourWordRealGame_evenMansourWordIdealGame_le,
    Cslib.Crypto.indistinguishable_evenMansourWordRealGame_evenMansourWordIdealGame,
    Cslib.Crypto.indistinguishable_singleKeyEvenMansourWordRealGame_evenMansourWordIdealGame
  ]
  review := .recorded
  scope := "Word-level two-key E_{k1,k2}(x) = P(x ⊕ k1) ⊕ k2 and single-key E_k(x) = P(x ⊕ k) ⊕ k \
    Even–Mansour block ciphers over n-bit strings in the bidirectional ideal-permutation model. \
    Establishes concrete query-bounded distinguishing bounds in the cipher-query budget Q_e and \
    primitive-query budget Q_π, together with asymptotic indistinguishability against uniform \
    strict oracle-PPT distinguishers (IsOraclePPT encBool)."

register_result "even-mansour-ideal-permutation-bounds" where
  title := "Finite-group Even–Mansour ideal-permutation bounds and necessity of both whitening keys"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 4.14 and Exercise 4.20",
      locator := "v0.6, Section 4.7.3–4.7.4, printed p. 159" },
    { paper := EvenMansour1997,
      theorem := unverified,
      locator := unverified },
    { paper := DunkelmanKellerShamir2012,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.EvenMansour.advantage_preWhitenKeyRecoveryGame_eq,
    Cslib.Crypto.EvenMansour.advantage_postWhitenKeyRecoveryGame_eq,
    Cslib.Crypto.EvenMansour.advantage_evenMansourProbRealGame_evenMansourProbIdealGame_le,
    Cslib.Crypto.EvenMansour.advantage_singleKeyEvenMansourProbRealGame_evenMansourProbIdealGame_le
  ]
  review := .recorded
  scope := "Information-theoretic ideal-permutation analysis over any finite group G for \
    probabilistic adaptive adversaries (ProbOracleComp) with cipher-query budget Q_e and \
    primitive-query budget Q_π. Proves bidirectional PRP bounds for both two-key and single-key \
    Even–Mansour, and proves that omitting either pre-whitening or post-whitening allows a \
    2-query adversary (1 cipher + 1 permutation query) to achieve key-recovery advantage \
    1 - |G|⁻¹."

register_result "luby-rackoff-finite-group-feistel-bounds" where
  title := "Finite-group 3-round PRP and 4-round strong-PRP Luby–Rackoff Feistel bounds"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 4.9 (finite-group query-bounded step)",
      locator := "v0.6, Section 4.5" },
    { paper := LubyRackoff1988,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.LubyRackoff.advantage_feistel3RandomRounds_prpIdealExperiment_le,
    Cslib.Crypto.LubyRackoff.prpAdvantage_feistel3Cipher_le,
    Cslib.Crypto.LubyRackoff.advantage_feistel4StrongRandomRounds_strongIdealExperiment_le,
    Cslib.Crypto.LubyRackoff.strongAdvantage_feistel4Cipher_le
  ]
  review := .recorded
  scope := "Finite-group query-bounded steps toward three- and four-round Luby–Rackoff security \
    over an additive group G (complementing the asymptotic oracle-PPT theorem in \
    CslibFrontier.Crypto.Computational.LubyRackoff). Bounds the forward PRP advantage of 3-round \
    Feistel and bidirectional strong-PRP advantage of 4-round Feistel against Q-query \
    ProbOracleComp adversaries in terms of 3 or 4 round-PRF reduction advantages plus quadratic \
    Q.choose 2 / |G| terms; no machine runtime certificates are attached at this layer."

register_result "luby-rackoff-three-round-cca-separation" where
  title := "Three-query chosen-ciphertext attack separating 3-round Feistel from a strong PRP"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Exercise 4.15(b)",
      locator := "v0.6, Section 4.1.3 and Exercise 4.15(b)" }
  ]
  theorems := [
    Cslib.Crypto.LubyRackoff.isQueryBounded_feistel3CCAAttack,
    Cslib.Crypto.LubyRackoff.eval_feistel3_feistel3CCAAttack,
    Cslib.Crypto.LubyRackoff.le_advantage_feistel3CCAAttack_idealStrongGame_of_ne,
    Cslib.Crypto.LubyRackoff.advantage_feistel3CCAAttack_idealStrongGame_pos
  ]
  review := .recorded
  scope := "Explicit 3-query bidirectional oracle distinguisher feistel3CCAAttack over any finite \
    additive group G. Accepts every 3-round Feistel permutation with probability 1, and for \
    l₀ ≠ l₁ achieves strong-PRP distinguishing advantage at least 1 - |G|⁻¹ - 4 * |G|⁻² against \
    idealStrongGame (and strictly positive advantage whenever |G| ≥ 3). Information-theoretic \
    oracle model without machine-runtime bounds."

register_result "sponge-ideal-permutation-collision-resistance" where
  title := "Ideal-permutation collision resistance of the sponge hash construction"
  topic := "cryptography"
  sources := [
    { paper := BertoniDaemenPeetersVanAssche2008,
      theorem := unverified,
      locator := unverified },
    { paper := KatzLindell2020,
      theorem := "Construction 7.6",
      locator := "3rd ed., Section 7.3.3" }
  ]
  theorems := [
    Cslib.Crypto.Sponge.succProbability_spongeBlockCollisionExp_le,
    Cslib.Crypto.Sponge.succProbability_spongeHashCollisionExp_prefixBits_le,
    Cslib.Crypto.Sponge.negligible_spongeHashCollisionExp_prefixBits
  ]
  review := .recorded
  scope := "Information-theoretic collision-resistance bounds for the sponge construction against \
    randomized adaptive ProbOracleComp adversaries making forward and inverse queries to a \
    uniform random permutation on R × C. Bounds collision success by 2 * Q² / 2^c + \
    2 * Q.choose 2 / 2^v where Q bounds the adversary's queries plus absorption of both output \
    messages, and derives asymptotic Negligible collision probability when 2^(-c) and 2^(-v) are \
    negligible and Q is polynomially bounded."

register_result "sponge-fixed-output-indifferentiability" where
  title := "Fixed-output-length indifferentiability of the sponge construction"
  topic := "cryptography"
  sources := [
    { paper := BertoniDaemenPeetersVanAssche2008,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.spongeRF_indifferentiable,
    Cslib.Crypto.spongeRP_indifferentiable,
    Cslib.Crypto.spongeRF_pad10star_indifferentiable,
    Cslib.Crypto.spongeRP_pad10star_indifferentiable
  ]
  review := .recorded
  scope := "Query-bounded information-theoretic indifferentiability upper bounds (Q² / |C| for \
    random transformation and Q² / |C| + Q(Q - 1) / (2|R||C|) for random permutation) for the \
    sponge construction with fixed (k + 1)-rate-block outputs (not extendable XOF/VOF) and any \
    injective nonzero-final-block padding IsSpongePadding, instantiated with pad10star. Holds \
    against arbitrary CostBounded distinguishers without computational runtime bounds on D or the \
    simulator."

register_result "plain-merkle-damgard-length-extension-attack" where
  title := "Length-extension non-indifferentiability lower bound for plain Merkle–Damgård"
  topic := "cryptography"
  sources := [
    { paper := CoronDodisMalinaudPuniya2005,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.mdIndiffLenExt_real_eq_pure_true,
    Cslib.Crypto.le_indiffAdvantage_mdIter
  ]
  review := .recorded
  scope := "Query-bounded information-theoretic non-indifferentiability step for unpadded \
    block-level Merkle–Damgård iteration mdIter over a compression oracle H × B → H. The \
    3-query randomized distinguisher mdIndiffLenExtDistinguisher accepts the real world with \
    probability 1 and achieves distinguishing advantage at least 1 - qS / |B| - 1 / |H| against \
    every simulator making at most qS ideal queries on its initial call; no machine runtime \
    bounds are attached."

register_result "prefix-free-merkle-damgard-indifferentiability" where
  title := "Query-bounded indifferentiability of prefix-free Merkle–Damgård"
  topic := "cryptography"
  sources := [
    { paper := CoronDodisMalinaudPuniya2005,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.indiffAdvantage_prefixFreeMD_le,
    Cslib.Crypto.indiffAdvantage_prefixFreeMD_stopBitEncode_le
  ]
  review := .recorded
  scope := "Query-bounded information-theoretic indifferentiability step proving distinguishing \
    advantage at most Q² / |H| for compression-call budget Q over any decodable prefix-free \
    encoding IsPrefixFreeEncoding, concretely instantiated with stopBitEncode / stopBitDecode. \
    The simulator simPrefixFreeMD makes at most 1 ideal-functionality query per compression call \
    and is noncomputable with no computational runtime bound."

register_result "uowhf-target-collision-resistant-tree-hash" where
  title := "Target collision resistance (UOWHF) and independent-key tree domain extension"
  topic := "cryptography"
  sources := [
    { paper := NaorYung1989,
      theorem := unverified,
      locator := "Section 2 and March 13, 1995 revision Section 2.3" },
    { paper := BonehShoup2023,
      theorem := "Attack Game 8.5 and Definition 8.7",
      locator := "v0.6, Sections 8.11.2–8.11.3, printed pp. 337–340" },
    { paper := Goldreich2004,
      theorem := "Propositions 6.4.25 and 6.4.27",
      locator := "Sections 6.4.3 and 6.4.3.2 (June 2003 draft)" }
  ]
  theorems := [
    Cslib.Crypto.CollisionResistantOn.targetCollisionResistantOn,
    Cslib.Crypto.succProbability_targetCollisionGame_uowhfTreeHash_le,
    Cslib.Crypto.KeyedCompressionFamily.targetCollisionResistant_treeHash
  ]
  review := .recorded
  scope := "Formalizes two-stage uniform strict-PPT TargetCollisionResistantOn (UOWHF) security \
    where the target input is chosen before key sampling. Proves that full CollisionResistantOn \
    implies TargetCollisionResistantOn, gives the concrete tree-hash reduction bound \
    succProbability_targetCollisionGame_uowhfTreeHash_le, and proves that independent-key tree \
    hashing preserves TargetCollisionResistant for any KeyedCompressionFamily."

register_result "collision-resistant-generic-ppt-attacks" where
  title := "Certified PPT brute-force and birthday collision finders refute short-digest CRHFs"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Lemma 8.2 and Algorithm BirthdayAttack",
      locator := "v0.6, Section 8.3, printed pp. 293–295" }
  ]
  theorems := [
    Cslib.Crypto.succProbability_bruteForceCollisionFinder,
    Cslib.Crypto.half_le_succProbability_birthdayCollisionFinder,
    Cslib.Crypto.not_collisionResistantOn_of_birthday,
    Cslib.Crypto.not_collisionResistantOn_of_bruteForce,
    Cslib.Crypto.not_collisionResistant_of_two_pow_polyTime
  ]
  review := .recorded
  scope := "Word-level certified strict-PPT CollisionFinder implementations for brute force \
    (success probability 1 on > 2^ℓ(n) distinct valid messages) and the birthday attack (success \
    probability ≥ 1/2 with ⌈2√N⌉ + 1 uniform samples when 100 N ≤ 2^msgLen(n), N = 2^ℓ(n)). \
    Refutes CollisionResistantOn whenever 2^ℓ(n) is unary polynomial-time computable (covering \
    constant and logarithmic digest lengths)."

section
open Cslib.Crypto.PrimeOrderGroupFamily

register_result "chameleon-hash-fair-coin-collision-resistance" where
  title := "Discrete-log chameleon hash fair-coin trapdoor indistinguishability and collision \
    resistance"
  topic := "cryptography"
  sources := [
    { paper := Pedersen1991,
      theorem := "Theorem 3.1",
      locator := "Section 3" },
    { paper := BonehShoup2023,
      theorem := unverified,
      locator := "v0.6, Sections 8.1.1 and 10.6.1" }
  ]
  theorems := [
    advantage_dlWordTrapdoorGameProb_le,
    dlWordTrapdoorIndistinguishable_prob,
    succProbability_collisionGameFor_dlChameleonWordHash_le_discreteLogGame,
    DiscreteLog.collisionResistantForOn_dlChameleonWordHash
  ]
  review := .recorded
  scope := "Over any PrimeOrderGroupFamily F with parameter setup, fair-coin key and randomness \
    sampling yields unconditional trapdoor-forging indistinguishability within concrete advantage \
    2 / 2^n (advantage_dlWordTrapdoorGameProb_le, dlWordTrapdoorIndistinguishable_prob) and \
    word-level collision resistance CollisionResistantForOn under F.DiscreteLog setup via a \
    certified uniform strict-PPT discrete-log reduction (following Krawczyk–Rabin NDSS 2000 \
    in plain prose)."

end

register_result "xor-aggregate-mac-restricted-prf-security" where
  title := "Fixed-sender signing-only XOR aggregate MAC security from pseudorandom functions"
  topic := "cryptography"
  sources := [
    { paper := KatzLindell2008,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.AggregateMAC.succProbability_aggMacEufCmaGame_le,
    Cslib.Crypto.PseudorandomFunction.aggMacEufCma,
    Cslib.Crypto.AggregateMAC.succProbability_aggMacMultiEufCmaGame_le,
    Cslib.Crypto.PseudorandomFunction.aggMacMultiEufCma
  ]
  review := .recorded
  scope := "Restricted step (distinct from Katz–Lindell 2008 Theorem 1): proves single-key \
    AggMacEUFCMA and constant-t-sender multi-key AggMacMultiEUFCMA security from a \
    PseudorandomFunction against uniform strict oracle-PPT forgers using fixed-width n-bit \
    messages/tags, list batches under odd-multiplicity freshness hasOddFreshEntry, and \
    signing-only oracle access without adaptive key corruption or polynomially varying sender \
    counts."

register_result "carter-wegman-unconditional-delta-uhf-mac" where
  title := "Unconditional one-time and issued-counter Carter–Wegman MACs from Δ-universal hashing"
  topic := "cryptography"
  sources := [
    { paper := WegmanCarter1981,
      theorem := unverified,
      locator := unverified },
    { paper := BonehShoup2023,
      theorem := "Lemma 7.11 and Theorem 7.12",
      locator := "v0.6, Section 7.6" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.CarterWegman.oneTimeGame_le,
    Cslib.Crypto.Protocols.CarterWegman.oneTimeStrongGame_le,
    Cslib.Crypto.Protocols.CarterWegman.counterGame_le,
    Cslib.Crypto.Protocols.CarterWegman.counterStrongGame_le
  ]
  review := .recorded
  scope := "Information-theoretic unforgeability bounds for Carter–Wegman MACs built from any \
    ε-almost-Δ-universal hash family IsDeltaUniversalHash seed hash ε into a finite additive \
    group Y masked by uniform one-time pads. Bounds both ordinary and strong one-time forgery and \
    adaptive multi-query issued-counter forgery by ε with zero query degradation."

register_result "carter-wegman-concrete-hash-instantiations" where
  title := "Concrete polynomial and linear-hash Carter–Wegman MAC instantiations"
  topic := "cryptography"
  sources := [
    { paper := WegmanCarter1981,
      theorem := unverified,
      locator := unverified },
    { paper := BonehShoup2023,
      theorem := "Theorems 7.9 and 7.10 (Boolean-matrix linear-hash step instances)",
      locator := "v0.6, Sections 7.4 and 7.5.1, printed pp. 270 and 274" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.CarterWegman.oneTimeGame_xpolyHash_le,
    Cslib.Crypto.Protocols.CarterWegman.counterStrongGame_xpolyHash_le,
    Cslib.Crypto.PseudorandomFunction.sufCma_linearHashNonceMAC,
    Cslib.Crypto.PseudorandomFunction.sufCma_linearHashRandomMAC
  ]
  review := .recorded
  scope := "Instantiates unconditional one-time and issued-counter Carter–Wegman MACs with \
    finite-field polynomial hashing xpolyHash (bound (ℓ + 1) / |F| on messages of length ≤ ℓ), \
    and instantiates computational nonce-based (linearHashNonceMAC) and randomized-nonce \
    (linearHashRandomMAC) Carter–Wegman SUF-CMA MACs as concrete Boolean-matrix linear-hash \
    step instances (rather than the general arbitrary-DUF Theorems 7.9–7.10) from any \
    PseudorandomFunction against uniform strict oracle-PPT forgers."

register_result "strong-prp-bidirectional-forgetful-switching" where
  title := "Bidirectional strong-PRP switching against the forgetful sampler and 2-query tightness"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 4.6 (bidirectional forgetful-sampler analogue)",
      locator := "v0.6, Section 4.1.3 and Section 4.4.3, printed p. 134" }
  ]
  theorems := [
    Cslib.Crypto.PRP.advantage_strongIdealExperiment_forgetful_le,
    Cslib.Crypto.PRP.eval_strongIdealExperiment_eq_forgetful_of_subsingleton,
    Cslib.Crypto.PRP.advantage_strongAdaptiveInverseHitTest
  ]
  review := .recorded
  scope := "Information-theoretic bound showing that any Q-query bidirectional probabilistic \
    adversary (PRP.StrongAdversary D) distinguishes a uniform random permutation of finite D from \
    the lazy forgetfulAnswer sampler with advantage at most Q.choose 2 / |D|. Distribution \
    equality holds on subsingletons, and the computable 2-query adaptive distinguisher \
    strongAdaptiveInverseHitTest attains exact advantage |D|⁻¹ whenever |D| ≥ 2 and a \
    fixed-point-free step exists."

register_result "prg-finite-modular-reduction-bound" where
  title := "Modular reduction advantage bound for finite pseudorandom generators"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Example 3.3 (finite concrete bound)",
      locator := "v0.6, Section 3.11, printed pp. 86–87" }
  ]
  theorems := [
    Cslib.Crypto.PRG.Generator.advantage_modNat_le
  ]
  review := .recorded
  scope := "For any finite generator G : PRG.Generator Seed (Fin N) and nonzero modulus m, the \
    modularly reduced generator G.modNat m : Generator Seed (ZMod m) satisfies \
    (G.modNat m).advantage adversary ≤ G.advantage (fun y => adversary (y.val : ZMod m)) + m / N \
    for every distinguisher adversary : Adversary (ZMod m). The asymptotic PPT counterpart \
    lives in CslibFrontier.Crypto.Computational.PseudorandomGenerator.ModReduction."

register_result "yao-weak-to-strong-owf-amplification" where
  title := "Yao's hardness amplification from weak to strong one-way functions"
  topic := "cryptography"
  sources := [
    { paper := Yao1982,
      theorem := unverified,
      locator := unverified },
    { paper := Goldreich2001,
      theorem := "Theorem 2.3.2",
      locator := "Vol. 1, Section 2.3" },
    { paper := LiuPass2020,
      theorem := "Theorem 2.3",
      locator := "arXiv:2009.11514v1, Section 2.1, p. 8" }
  ]
  theorems := [
    Cslib.Crypto.WeakOneWay.exists_oneWay,
    Cslib.Crypto.exists_oneWay_of_exists_weakOneWay,
    Cslib.Crypto.exists_oneWay_iff_exists_weakOneWay
  ]
  review := .recorded
  scope := "Equivalence between the existence of a uniform WeakOneWay function and a uniform \
    strong OneWay function (both against uniform strict-PPT inverters). Proved by output-length \
    normalization followed by parallel direct product on k(n) = 2 q(n+1)(n+1) blocks and a \
    certified uniform strict-PPT planted-slot repeated-trial inverter."

register_result "hard-core-predicate-one-bit-prg" where
  title := "Hard-core predicate indistinguishability and one-bit PRG expansion from OWPs"
  topic := "cryptography"
  sources := [
    { paper := Goldreich1998Fragments,
      theorem := "Theorem 3.4.1 (step)",
      locator := "Version 2.03 (1998 draft), p. 91" },
    { paper := Trevisan2009PRG,
      theorem := "Theorem 2 (step)",
      locator := "CS276 Lecture 13" },
    { paper := AroraBarak09,
      theorem := unverified,
      locator := "Chapter 9" }
  ]
  theorems := [
    Cslib.Crypto.hardCore_advantage_le,
    Cslib.Crypto.HardCore.indistinguishable,
    Cslib.Crypto.OneWayPermutation.pseudorandomGenerator_of_hardCore
  ]
  review := .recorded
  scope := "HardCore is novel to this library (polytime computable and computationally \
    unpredictable against uniform strict-PPT predictors receiving unary seed length), so this \
    is a step rather than the cited textbook theorem. Proves the concrete average-prediction-\
    bias distinguishing bound hardCore_advantage_le via certified strict-PPT predictors, \
    indistinguishability of (f x, predicate x) from (f x, U₁), and conditional 1-bit PRG \
    expansion OneWayPermutation.pseudorandomGenerator_of_hardCore for any OneWayPermutation f."

register_result "owf-implies-p-ne-np" where
  title := "Existence of one-way functions separates P from NP"
  topic := "cryptography"
  sources := [
    { paper := Goldreich2001,
      theorem := unverified,
      locator := "Vol. 1, Chapter 2" },
    { paper := KatzLindell2020,
      theorem := "Exercise 8.11",
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.OneWay.preimagePrefix_notMem_P,
    Cslib.Crypto.OneWay.P_ne_NP,
    Cslib.Crypto.OneWay.SAT_notMem_P
  ]
  review := .recorded
  scope := "For any uniform OneWay function f, the preimage-prefix language preimagePrefix f lies \
    in NP (under encPreimagePrefix) but not in P, because bit-by-bit prefix search yields a \
    deterministic polynomial-time inverter contradicting OneWay. Hence P ≠ NP (at \
    encPreimagePrefix) and SAT ∉ P encCNF via Cook–Levin."

register_result "owf-implies-np-not-subset-bpp" where
  title := "Existence of one-way functions puts NP and SAT outside BPP"
  topic := "cryptography"
  sources := [
    { paper := Goldreich2001,
      theorem := unverified,
      locator := "Vol. 1, Chapter 2" }
  ]
  theorems := [
    Cslib.Crypto.OneWay.preimagePrefix_notMem_BPP,
    Cslib.Crypto.OneWay.not_NP_subset_BPP,
    Cslib.Crypto.OneWay.SAT_notMem_BPP
  ]
  review := .recorded
  scope := "For any uniform OneWay function f, preimagePrefix f ∉ BPP encPreimagePrefix: \
    amplifying a BPP decider to error ≤ 2^(-(L+1)) and running randomized bit-by-bit prefix \
    search on shared coins gives a uniform strict-PPT inverter succeeding with probability ≥ 1/2 \
    by a union bound. Consequently ¬ NP ⊆ BPP and SAT ∉ BPP encCNF via Cook–Levin."
