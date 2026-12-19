/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.Messaging.DoubleRatchet
import CslibFrontier.Crypto.Protocols.Messaging.TreeKEM
import CslibFrontier.Crypto.Protocols.Messaging.MLS

/-!
# Collected results: Double Ratchet, TreeKEM, and IETF MLS key schedule
-/

register_result "double-ratchet-cka-fs-pcs" where
  title := "Continuous Key Agreement (CKA) and Double Ratchet multi-epoch correctness, \
    computational Forward Secrecy, and 1-epoch PCS healing"
  topic := "cryptography"
  sources := [
    { paper := AlwenCorettiDodis2019,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Messaging.DoubleRatchet.kemCKA_correct,
    Cslib.Crypto.Protocols.Messaging.DoubleRatchet.DoubleRatchetScheme.ofKEM_correct,
    Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordDoubleRatchet_forwardSecret,
    Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordDoubleRatchet_pcsOneEpochSecure
  ]
  corollaries := [
    Cslib.Crypto.Protocols.Messaging.DoubleRatchet.DoubleRatchetScheme.symmetricChain_agree,
    Cslib.Crypto.Protocols.Messaging.DoubleRatchet.otpKEM_correct,
    Cslib.Crypto.Protocols.Messaging.DoubleRatchet.advantage_wordFS_ideal_eq_zero,
    Cslib.Crypto.Protocols.Messaging.DoubleRatchet.advantage_wordPCS_ideal_eq_zero,
    Cslib.Crypto.Protocols.Messaging.DoubleRatchet.staticPCS_keyRecovery_advantage_eq_one,
    Cslib.Crypto.Protocols.Messaging.DoubleRatchet.not_wordFS_leakingKDF,
    Cslib.Crypto.Protocols.Messaging.DoubleRatchet.not_wordPCS_staticKEM
  ]
  review := .recorded
  scope := "Formalizes alternating ping-pong CKA (kemCKA) and DoubleRatchetScheme (symmetric \
    chain plus asymmetric root-KDF ratcheting) with multi-epoch correctness on typed records, plus \
    word-level asymptotic computational Forward Secrecy (under PseudorandomFunctionOver alone) and \
    1-epoch PCS healing (under Encryption.KEMINDCPA and PseudorandomFunctionOver) against uniform \
    strict PPT distinguishers (IsPPT encBool) with certified PPT reductions. Models passive \
    epoch-boundary state compromise followed by honest asymmetric ratcheting rather than full \
    adaptive active-adversary immediate decryption of Alwen–Coretti–Dodis (EUROCRYPT 2019). \
    Ships checked non-vacuity witnesses (Game.advantage = 0) and negative attack witnesses \
    (staticDoubleRatchet key recovery with Game.advantage = 1, plus PPT refutations of word FS \
    and word PCS)."

register_result "treekem-cgka-invariant-agreement-pcs" where
  title := "TreeKEM ratchet-tree resolution, invariant preservation across Update/Add/Remove, \
    group-key agreement consistency, and m-copath computational PCS healing"
  topic := "cryptography"
  sources := [
    { paper := RFC9420,
      theorem := unverified,
      locator := unverified },
    { paper := AlwenCorettiDodisTse2020,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Messaging.TreeKEM.treeInvariant_applyUpdate,
    Cslib.Crypto.Protocols.Messaging.TreeKEM.treeInvariant_applyAdd,
    Cslib.Crypto.Protocols.Messaging.TreeKEM.treeInvariant_applyRemove,
    Cslib.Crypto.Protocols.Messaging.TreeKEM.applyRemove_excludes_from_resolution,
    Cslib.Crypto.Protocols.Messaging.TreeKEM.treeKEM_group_key_agreement,
    Cslib.Crypto.Protocols.Messaging.TreeKEM.treeKEM_pcsHealing_secure
  ]
  corollaries := [
    Cslib.Crypto.Protocols.Messaging.TreeKEM.mem_resolution_spec,
    Cslib.Crypto.Protocols.Messaging.TreeKEM.exists_mem_resolution_of_active_leaf,
    Cslib.Crypto.Protocols.Messaging.TreeKEM.otpTreeKEMScheme_correct,
    Cslib.Crypto.Protocols.Messaging.TreeKEM.advantage_treeKEMPCS_ideal_eq_zero,
    Cslib.Crypto.Protocols.Messaging.TreeKEM.brokenNoRekey_recovery_advantage_eq_one,
    Cslib.Crypto.Protocols.Messaging.TreeKEM.not_treeKEMPCS_staticKEM,
    Cslib.Crypto.Protocols.Messaging.TreeKEM.brokenNoBlankRemove_recovery_advantage_eq_one
  ]
  review := .recorded
  scope := "Formalizes typed complete binary ratchet trees of height h (2 ^ h leaves) with \
    level/offset coordinates, blank/populated nodes, resolution, TreeInvariant preservation under \
    Update, Add, and Remove (blanking the direct path), and multi-member group-key agreement, plus \
    asymptotic m-copath computational PCS healing on the corresponding word-level game (encrypting \
    freshLeaf across m copath KEM keys) under Encryption.KEMINDCPA and PseudorandomFunctionOver \
    via an m-step certified PPT hybrid reduction. Adaptive malicious proposals, left-balanced \
    dynamic tree growth, and HPKE authenticated metadata are out of scope. Ships checked \
    non-vacuity (Game.advantage = 0) and negative attack witnesses (parameterized \
    noRekeyRecoveryExperiment and no-blank Remove key recovery with Game.advantage = 1, plus \
    direct PPT refutation of treeKEMPCSRealGame under static copath keys for arbitrary polytime \
    length-preserving kdf)."

register_result "mls-epoch-key-schedule-fs-pcs-binding" where
  title := "IETF MLS epoch key schedule session agreement, epoch Forward Secrecy, end-to-end \
    TreeKEM+MLS PCS healing, and GroupContext binding"
  topic := "cryptography"
  sources := [
    { paper := RFC9420,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Messaging.MLS.mlsCommitEpoch_group_agreement,
    Cslib.Crypto.Protocols.Messaging.MLS.mls_epoch_forwardSecret,
    Cslib.Crypto.Protocols.Messaging.MLS.mls_treeKEM_pcsHealing_secure,
    Cslib.Crypto.Protocols.Messaging.MLS.mls_groupContext_binding_of_injective,
    Cslib.Crypto.Protocols.Messaging.MLS.mls_groupContext_domainSeparation
  ]
  corollaries := [
    Cslib.Crypto.Protocols.Messaging.MLS.advantage_mlsEpochFS_ideal_eq_zero,
    Cslib.Crypto.Protocols.Messaging.MLS.advantage_mlsTreeKEMPCS_ideal_eq_zero,
    Cslib.Crypto.Protocols.Messaging.MLS.advantage_mlsContextSep_xor_brokenAttacker_lt_one,
    Cslib.Crypto.Protocols.Messaging.MLS.not_mlsEpochFS_leakingKDF,
    Cslib.Crypto.Protocols.Messaging.MLS.brokenNoCommitSecret_recovery_advantage_eq_one,
    Cslib.Crypto.Protocols.Messaging.MLS.not_mlsPCS_noCommitSecret,
    Cslib.Crypto.Protocols.Messaging.MLS.not_mlsTreeKEMPCS_staticKEM,
    Cslib.Crypto.Protocols.Messaging.MLS.brokenNoContext_collision_advantage_eq_one,
    Cslib.Crypto.Protocols.Messaging.MLS.not_mlsContextSep_noContext
  ]
  review := .recorded
  scope := "Formalizes the typed MLS epoch key schedule (GroupContext, EpochSecrets, MLSSchedule, \
    MLSGroupState erasing intermediate joiner and epoch secrets) composed with TreeKEM commits for \
    multi-member session agreement and algebraic binding, plus word-level computational epoch \
    Forward Secrecy under PseudorandomFunctionOver, end-to-end TreeKEM + MLS PCS healing chaining \
    TreeKEM.treeKEM_pcsHealing_secure through XOR-combined joinerSecret, context-bound ctxKDF, and \
    expandKDF, and computational GroupContext domain separation. PSK injection, external commits, \
    confirmation-tag MAC verification, and Welcome messages are out of scope. Ships checked \
    non-vacuity and negative attack witnesses directly on all three canonical word-level games \
    (mlsEpochFSRealGame, mlsTreeKEMPCSRealGame, mlsContextSepRealGame) plus Game.advantage = 1 \
    recovery and collision witnesses."
