/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump

/-!
# Collected results: Salted random-oracle TLS 1.3-style session-resumption ticket encryption
-/

register_result "airom-salted-session-resump-defs" where
  title := "Salted session-resumption ticket correctness, tidiness, and experiment definitions"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSessionResump.openTicket_sealTicket,
    Cslib.Crypto.AIROM.SaltedSessionResump.serverResume_sealTicket,
    Cslib.Crypto.AIROM.SaltedSessionResump.sealTicket_eq_of_openTicket_eq_some,
    Cslib.Crypto.AIROM.SaltedSessionResump.sealTicket_injective,
    Cslib.Crypto.AIROM.SaltedSessionResump.isQueryBounded_resumpRealExp,
    Cslib.Crypto.AIROM.SaltedSessionResump.isQueryBounded_resumpIdealExp,
    Cslib.Crypto.AIROM.SaltedSessionResump.resump_advantage_eq_zero_of_queries_zero
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) defining domain-separated \
    salted random-oracle TLS 1.3-style PSK / session-resumption ticket encryption over \
    ResumpDomain Salt K N RNonce n. Server seals resumption master secret rms under ticket key \
    k_s and salt a via salted RO Encrypt-then-MAC (sealTicket / openTicket) and derives fresh \
    resumption session keys H(a, tagRes rms n_c n_s). Proves exact decryption and key-derivation \
    correctness, ciphertext tidiness and injectivity, adaptive ticket INT-CTXT / IND-CCA / \
    IND$-CPA and cross-session resumption IND$ experiments, and (q + 1) * (T + 3) query bounds \
    with zero advantage at q = 0."

register_result "airom-salted-session-resump-tickets" where
  title := "Salted session-ticket INT-CTXT, IND$-CPA, and IND-CCA bounds in BF-ROM, ROM, and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSessionResump.bfrom_ticketIntCtxt_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.rom_ticketIntCtxt_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.airom_ticketIntCtxt_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.airom_ticketIntCtxt_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.negligible_airom_ticketIntCtxt,
    Cslib.Crypto.AIROM.SaltedSessionResump.bfrom_ticketCpa_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.rom_ticketCpa_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.airom_ticketCpa_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.airom_ticketCpa_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.negligible_airom_ticketCpa,
    Cslib.Crypto.AIROM.SaltedSessionResump.bfrom_ticketCca_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.rom_ticketCca_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.airom_ticketCca_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.airom_ticketCca_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.negligible_airom_ticketCca
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) reducing adaptive \
    stateless ticket INT-CTXT, IND$-CPA, and IND-CCA in BF-ROM and AI-ROM to SaltedAE by \
    splitting ResumpDomain into independent SaltedAEDomain and ResKdfDomain bit-fixing oracles \
    and simulating .tagRes queries via aeSimHandler. Proves concrete (P, T)-BF-ROM bounds, \
    junk-free pure-ROM and S = 0 AI-ROM corollaries, (S, T)-AI-ROM bounds (1 <= P; unconditional \
    in slack for INT-CTXT, 0 < slack for secrecy), and asymptotic Negligible theorems."

register_result "airom-salted-session-resump-ind" where
  title := "Cross-session resumption key IND$ security in BF-ROM, ROM, and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSessionResump.bfrom_resump_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.rom_resump_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.airom_resump_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.airom_resump_le_exp,
    Cslib.Crypto.AIROM.SaltedSessionResump.airom_resump_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.airom_resump_sqrt_le,
    Cslib.Crypto.AIROM.SaltedSessionResump.negligible_airom_resump
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving cross-session \
    resumption key IND$ security in BF-ROM, pure ROM (P = 0), zero-advice AI-ROM (S = 0), and \
    general (S, T)-AI-ROM (exponential, linearized, balanced square-root, and asymptotic \
    Negligible). Hop 1 replaces sealed tickets with a server-side (tk, rms) lookup table via \
    bfrom_saltedAE_indCca_le; Hop 2 telescopes a q-step hybrid over issued tickets via \
    bfrom_slice_avg_diff_le, Latch.abs_run_agree_sub_le, and blind RNonce cylinderAcc induction."

register_result "airom-salted-session-resump-separation" where
  title := "Unsalted ticket/resumption preprocessing breaks and salted-vs-unsalted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSessionResump.isQueryBounded_unsaltedTicketCpaAdversary,
    Cslib.Crypto.AIROM.SaltedSessionResump.advantage_unsaltedTicketCpaAdversary_ge,
    Cslib.Crypto.AIROM.SaltedSessionResump.salted_vs_unsalted_ticketCpa_separation,
    Cslib.Crypto.AIROM.SaltedSessionResump.isQueryBounded_unsaltedResumpAdversary,
    Cslib.Crypto.AIROM.SaltedSessionResump.advantage_unsaltedResumpAdversary_ge,
    Cslib.Crypto.AIROM.SaltedSessionResump.salted_vs_unsalted_resump_separation
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) constructing zero-query \
    preprocessing distinguishers against unsalted (Salt = Unit) ticket IND$-CPA and \
    cross-session resumption IND$, proving concrete >= 1 / 2 vs < 1 / 4 salted separation \
    witnesses at S = 4096, T = 0, and closing T = 1 and asymptotic non-vacuity examples."
