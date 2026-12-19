/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.CollisionResistant.GenericAttacks
import CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt
import CslibFrontier.Crypto.Computational.EvenMansour
import CslibFrontier.Crypto.Computational.GGM.Security
import CslibFrontier.Crypto.Computational.OneWay.Amplification
import CslibFrontier.Crypto.Computational.OneWay.BPP
import CslibFrontier.Crypto.Computational.OneWay.NP
import CslibFrontier.Crypto.Computational.TargetCollisionResistant
import CslibFrontier.Crypto.Computational.WeakPRF
import CslibFrontier.Crypto.Primitives.BlockCipher.CBCMAC
import CslibFrontier.Crypto.Primitives.ChameleonHash.ProbComp
import CslibFrontier.Crypto.Primitives.PRP.StrongSwitching
import CslibFrontier.Crypto.Protocols.Cipher.EvenMansour
import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.CCAAttack
import CslibFrontier.Crypto.Protocols.MAC.CarterWegman

/-!
# Collected results: Symmetric cryptography atlas

Result registry entries covering symmetric authenticated encryption, pseudorandom functions and
permutations, Even–Mansour and Luby–Rackoff constructions, hash collision resistance and UOWHF
tree hashing, chameleon hashes, Carter–Wegman issued-counter MACs, and one-way function
foundations.
-/

register_result "cbc-mac-smoothness-and-forgery-separations" where
  title := "Prefix-free CBC-MAC smoothness and six structural forgery separations"
  topic := "cryptography"
  sources := [
    { paper := KatzLindell2020,
      theorem := "Claim 4.13 and Exercises 4.13–4.16",
      locator := "3rd ed., Section 4.4, p. 125 and p. 142" }
  ]
  theorems := [
    Cslib.Crypto.cbcSmooth_of_prefixFree,
    Cslib.Crypto.cbcTwoToFourAttack_valid,
    Cslib.Crypto.cbcToThreeAttack_valid,
    Cslib.Crypto.cbcLeakedTagsAttack_valid,
    Cslib.Crypto.cbcRandomIVAttack_valid,
    Cslib.Crypto.cbcLengthSuffixAttack_valid,
    Cslib.Crypto.zeroPadAttack_valid
  ]
  review := .recorded
  scope := "Proves (q, ℓ, q² ℓ² / (2 * 2 ^ n))-smoothness (CBCSmooth) of prefix-free CBC-MAC \
    over BitString n (cbcSmooth_of_prefixFree), together with deterministic ForgeryTrace.Valid \
    and equality separations (rather than PMF probability bounds) when prefix-freeness \
    (cbcTwoToFourAttack_valid, cbcToThreeAttack_valid), intermediate-tag hiding \
    (cbcLeakedTagsAttack_valid, requiring 0 < n), fixed zero IV (cbcRandomIVAttack_valid, \
    requiring 0 < n), length prepending (cbcLengthSuffixAttack_valid, requiring 4 ≤ n), or \
    injective padding (zeroPadAttack_valid, requiring 0 < n and 0 < ℓ) is violated. Full \
    computational prefix-free CBC-MAC PRF security is registered separately as \
    cbc-mac-prefix-free-prf."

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
      locator := "v0.6, Section 9.4.2, printed p. 369" }
  ]
  theorems := [
    Cslib.Crypto.indcpa_macThenEncrypt,
    Cslib.Crypto.eval_ciOneTimeGame_macThenEncrypt_extendCipher,
    Cslib.Crypto.not_ciphertextIntegrity_macThenEncrypt_extendCipher,
    Cslib.Crypto.advantage_ccaOneTimeGame_macThenEncrypt_extendCipher_eq_one,
    Cslib.Crypto.not_indcca_macThenEncrypt_extendCipher,
    Cslib.Crypto.macThenEncrypt_extendCipher_counterexample,
    Cslib.Crypto.PseudorandomFunction.prfMacThenEncryptExtend_counterexample
  ]
  review := .recorded
  scope := "Given a SymmetricCipher E, a MACScheme M with M.msgLen n = n, and a strictly monotone \
    polytime length schedule ptLen matching encoded (msg, tag) pairs, macThenEncrypt preserves \
    INDCPA (indcpa_macThenEncrypt). Extending any IND-CPA cipher via extendCipher (appending a \
    trailing ignored false bit) yields a 1-query uniform oracle-PPT CI adversary succeeding with \
    probability 1 (eval_ciOneTimeGame_macThenEncrypt_extendCipher) and a 2-query uniform \
    oracle-PPT CCA adversary achieving advantage 1 for n ≥ 1 \
    (advantage_ccaOneTimeGame_macThenEncrypt_extendCipher_eq_one). The combined theorems \
    macThenEncrypt_extendCipher_counterexample and prfMacThenEncryptExtend_counterexample \
    jointly establish E.extendCipher.INDCPA, M.SUFCMA, composed INDCPA, \
    ¬ OneTimeCiphertextIntegrity, ¬ CiphertextIntegrity, ¬ OneTimeINDCCA, and ¬ INDCCA (with \
    joint non-vacuity from any PseudorandomFunction)."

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
    binary tree evaluator GGM.eval is a length-preserving PseudorandomFunction (n-bit keys, \
    inputs, and outputs) against adaptive uniform strict oracle-PPT distinguishers. \
    PseudorandomGenerator.exists_pseudorandomFunction removes the doubling assumption using \
    polynomial-stretch PRG iteration. Primary pagination for GGM1986 Theorem 3 has not yet been \
    verified in manual/sources.md."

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
  scope := "Each weakSample oracle call samples a fresh uniform n-bit input and pairs it with \
    the keyed family's evaluation (real game) or random function's evaluation (ideal game) \
    rather than allowing adversary-chosen queries. Every uniform PseudorandomFunction is a \
    WeakPseudorandomFunction, and patching a family on the all-zero input (zeroPatch) preserves \
    WeakPseudorandomFunction while separating weak PRFs from adaptive PRFs and from EUF-CMA \
    prfMAC. Companion lemmas in the same module (advantage_weakPrfRealGame_zeroPatch_le and \
    not_eufCma_prfMAC_zeroPatch) establish the concrete Q / 2 ^ n weak-game bound and 0-query \
    MAC forgery. Exact textbook page locators are unverified."

register_result "even-mansour-word-prp-security" where
  title := "Word-level two-key and single-key Even–Mansour ideal-permutation PRP security"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 4.14 (single-permutation Even–Mansour case)",
      locator := "v0.6, Section 4.7, printed p. 159 (PDF p. 175)" }
  ]
  theorems := [
    Cslib.Crypto.advantage_evenMansourWordRealGame_evenMansourWordIdealGame_le,
    Cslib.Crypto.advantage_singleKeyEvenMansourWordRealGame_evenMansourWordIdealGame_le,
    Cslib.Crypto.indistinguishable_evenMansourWordRealGame_evenMansourWordIdealGame,
    Cslib.Crypto.indistinguishable_singleKeyEvenMansourWordRealGame_evenMansourWordIdealGame
  ]
  review := .recorded
  scope := "Word-level two-key E_{k1,k2}(x) = P(x ⊕ k1) ⊕ k2 (Even–Mansour 1997) and single-key \
    E_k(x) = P(x ⊕ k) ⊕ k (Dunkelman–Keller–Shamir 2012) block ciphers over n-bit strings in the \
    bidirectional ideal-permutation model, answering malformed queries of length ≠ n with []. \
    Proves the concrete bound 2 * Q_e * Q_π / 2 ^ n in cipher-query budget Q_e and \
    primitive-query budget Q_π, and asymptotic indistinguishability against IsOraclePPT encBool \
    distinguishers. Security is purely information-theoretic (IsOraclePPT is used only for its \
    polynomial query bound); covers the single-permutation |K| = 1, X' = X Even–Mansour case of \
    Boneh–Shoup Theorem 4.14 rather than the general keyed-cipher EX construction over X' ⊆ X."

register_result "even-mansour-whitening-key-necessity" where
  title := "Two-query key-recovery breaks when either Even–Mansour whitening key is omitted"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Exercise 4.20",
      locator := "v0.6, Section 4.7.3 and Exercise 4.20, printed p. 173 (PDF p. 189)" }
  ]
  theorems := [
    Cslib.Crypto.EvenMansour.advantage_preWhitenKeyRecoveryGame_eq,
    Cslib.Crypto.EvenMansour.advantage_postWhitenKeyRecoveryGame_eq
  ]
  review := .recorded
  scope := "Information-theoretic ideal-permutation analysis over any finite additive group G \
    ([AddGroup G] [Fintype G] [DecidableEq G], hence [Nonempty G]): omitting post-whitening \
    (preWhitenEquiv) or pre-whitening (postWhitenEquiv) lets an explicit 2-query deterministic \
    adversary (1 cipher query + 1 primitive permutation query) recover the key with probability \
    1 and achieve exact key-recovery advantage 1 - |G|⁻¹ against an independent ideal \
    permutation and uniform target key (degenerating to 0 at the trivial group |G| = 1)."

register_result "luby-rackoff-three-round-cca-separation" where
  title := "Three-query chosen-ciphertext attack separating 3-round Feistel from a strong PRP"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Exercise 4.15(b)",
      locator := "v0.6, Section 4.1.3 and Exercise 4.15(b), printed p. 172 (PDF p. 188)" }
  ]
  theorems := [
    Cslib.Crypto.LubyRackoff.isQueryBounded_feistel3CCAAttack,
    Cslib.Crypto.LubyRackoff.eval_feistel3_feistel3CCAAttack,
    Cslib.Crypto.LubyRackoff.le_advantage_feistel3CCAAttack_idealStrongGame_of_ne,
    Cslib.Crypto.LubyRackoff.advantage_feistel3CCAAttack_idealStrongGame_pos
  ]
  review := .recorded
  scope := "Explicit 3-query coin-free bidirectional OracleComp distinguisher feistel3CCAAttack \
    over any finite additive group G. Accepts every 3-round Feistel permutation with probability \
    1, achieves strong-PRP distinguishing advantage at least 1 - |G|⁻¹ - 4 * |G|⁻² against \
    idealStrongGame whenever l₀ ≠ l₁, and achieves strictly positive advantage given three \
    pairwise distinct elements l₀, l₁, l₂ : G (implying |G| ≥ 3). Information-theoretic oracle \
    model without machine-runtime bounds."

register_result "uowhf-target-collision-resistant-tree-hash" where
  title := "Target collision resistance (UOWHF) and independent-key tree domain extension"
  topic := "cryptography"
  sources := [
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
  scope := "Two-stage uniform strict-PPT TargetCollisionResistantOn (UOWHF; Naor–Yung 1989 §2 \
    and 1995 rev. §2.3; Boneh–Shoup Attack Game 8.5 and Definition 8.7, printed pp. 337–338), \
    proving CollisionResistantOn ⇒ TargetCollisionResistantOn and independent-key binary-tree \
    domain extension uowhfTreeHash with (n + 1) * keyLen n key length (distinct from Shoup's \
    linear single-key XOR-mask chain in Boneh–Shoup Theorem 8.13). Concrete bound \
    succProbability_targetCollisionGame_uowhfTreeHash_le incurs multiplicative loss \
    dyadicSize ((n + 1) * maxBlocks n) assuming n ≤ blockLen n, 1 ≤ maxBlocks n, \
    m₀.length ≤ maxBlocks n, and m₀.length, m₁.length < 2 ^ n. At fixed n, messages with \
    msg.length > 2 ^ n exceed the n-level tree capacity (top.headD [] discards extra roots); \
    asymptotic TargetCollisionResistant holds via PPT output-length bounds."

register_result "collision-resistant-generic-ppt-attacks" where
  title := "Certified PPT brute-force and birthday collision finders refute short-digest CRHFs"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Lemma 8.2",
      locator := "v0.6, Section 8.3, printed pp. 293–295 (PDF pp. 309–311)" }
  ]
  theorems := [
    Cslib.Crypto.succProbability_bruteForceCollisionFinder,
    Cslib.Crypto.half_le_succProbability_birthdayCollisionFinder,
    Cslib.Crypto.not_collisionResistantOn_of_birthday,
    Cslib.Crypto.not_collisionResistantOn_of_bruteForce,
    Cslib.Crypto.not_collisionResistant_of_two_pow_polyTime
  ]
  review := .recorded
  scope := "Word-level certified strict-PPT CollisionFinder implementations (complementing the \
    oracle-query entry birthday-collision-finder) for brute force (success probability 1 on a \
    list of > 2 ^ ℓ(n) distinct valid messages) and the birthday attack (success probability \
    ≥ 1/2 with ⌈2√N⌉ + 1 uniform samples when 100 N ≤ 2 ^ msgLen(n), N = 2 ^ ℓ(n)). \
    not_collisionResistant_of_two_pow_polyTime refutes unrestricted CollisionResistant H for \
    polytime H with ℓ(k.length)-bit digests whenever 2 ^ ℓ(n) is unary polytime; \
    not_collisionResistantOn_of_bruteForce and not_collisionResistantOn_of_birthday additionally \
    require polytime msgs (> 2 ^ ℓ(n) distinct valid messages) or polytime msgLen with \
    100 * 2 ^ ℓ(n) ≤ 2 ^ msgLen(n) and all msgLen(n)-bit messages valid. Both refutations \
    require 2 ^ ℓ(n) polynomial in n (constant/logarithmic digest lengths), and nothing compares \
    √N against N + 1 in machine time."

section
open Cslib.Crypto.PrimeOrderGroupFamily

register_result "chameleon-hash-fair-coin-collision-resistance" where
  title := "Discrete-log chameleon hash fair-coin trapdoor indistinguishability and collision \
    resistance"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    advantage_dlWordTrapdoorGameProb_le,
    dlWordTrapdoorIndistinguishable_prob,
    succProbability_collisionGameFor_dlChameleonWordHash_le_discreteLogGame,
    DiscreteLog.collisionResistantForOn_dlChameleonWordHash
  ]
  review := .recorded
  scope := "Library-original fair-coin ProbComp word-level discrete-log chameleon hash analysis \
    over any PrimeOrderGroupFamily F and arbitrary setup : ℕ → PMF F.Desc (motivated by \
    Krawczyk–Rabin NDSS 2000 and Pedersen's algebraic representation). Fair-coin nonzero-key and \
    randomness sampling yields unconditional trapdoor-forging indistinguishability within \
    concrete advantage 2 / 2 ^ n (advantage_dlWordTrapdoorGameProb_le) for any arbitrary \
    (possibly computationally unbounded) Admissible class (dlWordTrapdoorIndistinguishable_prob), \
    and a certified uniform strict-PPT discrete-log reduction on canonical framed-pair inputs \
    validDLChameleonInput with concrete bound 2 * Pr[discreteLogGame] + 1 / 2 ^ n \
    (succProbability_collisionGameFor_dlChameleonWordHash_le_discreteLogGame), establishing \
    CollisionResistantForOn under F.DiscreteLog setup."

end

register_result "carter-wegman-issued-counter-delta-uhf-mac" where
  title := "Unconditional multi-query issued-counter Carter–Wegman MACs from Δ-universal hashing"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.CarterWegman.counterSlotGame_le,
    Cslib.Crypto.Protocols.CarterWegman.counterGame_le,
    Cslib.Crypto.Protocols.CarterWegman.counterStrongGame_le
  ]
  review := .recorded
  scope := "Library-original information-theoretic multi-query issued-counter unforgeability \
    bounds (≤ ε with zero query degradation) for Carter–Wegman MACs built from any \
    IsDeltaUniversalHash seed hash ε into a finite additive group Y masked by fresh uniform \
    per-counter pads (motivated by Wegman–Carter 1981 and Boneh–Shoup v0.6 Section 7.4). Both \
    counterGame and counterStrongGame reject all unissued counter indices \
    (pads[idx]? = none → false), eliminating zero-query / unused-slot guessing and yielding the \
    ≤ ε bound without a 1 / |Y| floor. (One-time bounds specialize Boneh–Shoup Theorem 7.12, \
    registered separately as one-time-mac-from-pairwise-unpredictable-hash.)"

register_result "strong-prp-bidirectional-forgetful-switching" where
  title := "Bidirectional strong-PRP switching against the forgetful sampler and 2-query tightness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.PRP.advantage_strongIdealExperiment_forgetful_le,
    Cslib.Crypto.PRP.eval_strongIdealExperiment_eq_forgetful_of_subsingleton,
    Cslib.Crypto.PRP.advantage_strongAdaptiveInverseHitTest
  ]
  review := .recorded
  scope := "Library-original information-theoretic bidirectional switching bound (analogous to \
    Boneh–Shoup v0.6 Theorem 4.6, printed p. 135 / PDF p. 151, registered as prp-prf-switching, \
    comparing against the lazy forgetfulAnswer sampler rather than a random function): any \
    Q-query bidirectional PRP.StrongAdversary D over finite [Nonempty D] distinguishes a uniform \
    random permutation from forgetfulAnswer with advantage at most Q.choose 2 / |D|. Exact \
    distribution equality holds under [Subsingleton D] and [Nonempty D] \
    (eval_strongIdealExperiment_eq_forgetful_of_subsingleton), and given x₀ : D and a \
    fixed-point-free step : D → D (∀ y, step y ≠ y, implying |D| ≥ 2), the computable 2-query \
    adaptive distinguisher strongAdaptiveInverseHitTest attains exact advantage |D|⁻¹."

register_result "yao-weak-to-strong-owf-amplification" where
  title := "Yao's hardness amplification from weak to strong one-way functions"
  topic := "cryptography"
  sources := [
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
    strong OneWay function (both against uniform strict-PPT inverters), originally due to Yao \
    (FOCS 1982). Proved by output-length normalization followed by parallel direct product on \
    k(n) = 2 q(n+1)(n+1) blocks and a certified uniform strict-PPT planted-slot repeated-trial \
    inverter."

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
