/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.PAKE.CPace.Spec
import CslibFrontier.Crypto.Protocols.PAKE.SequentialCombiner

/-!
# Collected results: CFRG CPace PAKE and PQ-PAKE sequential combiner passive security
-/

register_result "cpace-pake-agreement-and-transcript-uniformity" where
  title := "CPace achieves exact initiator–responder key agreement and unconditional passive \
    transcript password hiding"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.PAKE.CPace.finish_respond_eq,
    Cslib.Crypto.Protocols.PAKE.CPace.passiveTranscript_uniform_nonzero,
    Cslib.Crypto.Protocols.PAKE.CPace.passiveTranscript_distrib_eq_of_ne_zero
  ]
  scope := "Library-original formalization of the initiator–responder core of \
    draft-irtf-cfrg-cpace over an abstract prime-order additive ZMod q-module G with \
    Fintype.card G = q: finish_respond_eq proves exact matching intermediate session key isk \
    whenever calcGenerator p inp ≠ 0 and both parties share (PRS, CI, sid); \
    passiveTranscript_uniform_nonzero proves the two-message passive transcript (Ya, Yb) is \
    distributed as two independent uniform elements of G \\ {0}; \
    passiveTranscript_distrib_eq_of_ne_zero deduces unconditional zero-information passive \
    password hiding across any two nonzero-generator inputs. Active-adversary UC PAKE security \
    and concrete ciphersuite test vectors remain open."

register_result "pqpake-sequential-combiner-passive-security" where
  title := "Sequential PAKE combiner achieves best-of-both-worlds passive key indistinguishability \
    and Stage-1 password hiding in the lazy ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.PAKE.seqCombine_honest_correctness,
    Cslib.Crypto.Protocols.PAKE.seqCombine_passiveKeyInd_adv_le_min,
    Cslib.Crypto.Protocols.PAKE.seqCombine_passwordHiding_of_stage1
  ]
  scope := "Library-original formalization of the sequential PAKE combiner underlying \
    draft-vos-cfrg-pqpake in the classical lazy random-oracle model: seqCombine_honest_correctness \
    proves honest key agreement; seqCombine_passiveKeyInd_adv_le_min bounds adaptive q-query \
    passive key-indistinguishability advantage by the minimum of Stage-1 and Stage-2 advantages \
    (up to q / |K₁| and q / |K₂|); seqCombine_passwordHiding_of_stage1 proves passive transcript \
    password hiding from Stage-1 unconditional password hiding plus Stage-1 key \
    indistinguishability even if Stage 2 leaks the ephemeral password-related string in plaintext. \
    Active sessions, Stage-2 computational password hiding, multi-session UC security, and QROM \
    bounds remain open."
