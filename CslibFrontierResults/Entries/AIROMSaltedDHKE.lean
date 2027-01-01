/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedDHKE

/-!
# Collected results: Salted hashed-Diffie-Hellman key exchange in AI-ROM and BF-ROM
-/

register_result "airom-salted-dhke-security" where
  title := "BF-ROM and conditional AI-ROM session-key indistinguishability of salted hashed-DH"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedDhke_le_hit,
    Cslib.Crypto.AIROM.saltedDhkeHit_le_mul_cdh,
    Cslib.Crypto.AIROM.bfrom_saltedDhke_le_cdh,
    Cslib.Crypto.AIROM.bfrom_saltedDhke_le_finiteCdh,
    Cslib.Crypto.AIROM.airom_saltedDhke_le_hit_exp_of_le,
    Cslib.Crypto.AIROM.airom_saltedDhke_le_hit_of_le,
    Cslib.Crypto.AIROM.airom_saltedDhke_le_cdh_of_le,
    Cslib.Crypto.AIROM.airom_saltedDhke_le_hit_sqrt_of_le,
    Cslib.Crypto.AIROM.airom_saltedDhke_le_cdh_sqrt_of_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedDhke_of_hit_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedDhke_of_cdh_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.airom_saltedDhke_le_zero_query
  ]
  review := .recorded
  scope := "Library-original formalization of salted hashed-Diffie-Hellman key exchange \
    (K = H(a, x * g, y * g, (x * y) * g)) over a ZMod q-module G with injective scalar map \
    c |-> c * g in CslibFrontier.Crypto.Models.AIROM.SaltedDHKE.{Defs,Security}. Using domain \
    Salt x (G x G) x G, logging queries via ProbOracleComp.simulateState, and resampling the \
    unfixed challenge coordinate via BitFixingOracle.toPMF_bind_update_uniform and \
    identicalUntilBad_latchHandler yields the tight (P, T)-BF-ROM bound \
    P / (|Salt| * q^2) + Pr[saltedDhkeHitExp] (bfrom_saltedDhke_le_hit) and the query-extraction \
    reduction saltedDhkeHit_le_mul_cdh to saltedDhkeCdhExperiment q g (saltedDhkeToCdh T B) and \
    averaged Cslib.Crypto.cdhAdvantage q g (saltedDhkeToFiniteCdh T B H a k) \
    (bfrom_saltedDhke_le_cdh, bfrom_saltedDhke_le_finiteCdh). AIROMAdversary is computationally \
    unbounded, and the CDH-form AI-ROM theorems (airom_saltedDhke_le_cdh_of_le, \
    airom_saltedDhke_le_cdh_sqrt_of_le, negligible_airom_saltedDhke_of_cdh_le) condition on an \
    explicit uniform (O, sigma) bound hCdh for the proof-built reduction saltedDhkeToCdh without \
    an efficiency certificate (computational CDH hardness remains open). Lifting through \
    airom_to_bfrom_distinguish_exp_of_le and airom_to_bfrom_distinguish_of_le yields conditional \
    linear, exponential, and balanced square-root (S, T)-AI-ROM reductions, the unconditional \
    zero-RO-query bound airom_saltedDhke_le_zero_query, and conditional asymptotic Negligible \
    lifts reusing Cslib.Crypto.AIROM.negligible_of_airom_poly over \
    P_d(n) := (n + 1)^(d + 1) * (S n + n + 1) * (T n + 1) without any lower-bound hypothesis on \
    |Salt n|."

register_result "airom-salted-dhke-separation" where
  title := "Salted vs. unsalted AI-ROM separation for hashed-Diffie-Hellman key exchange"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.advantage_unsaltedDhkeTableAdversary_eq,
    Cslib.Crypto.AIROM.salted_vs_unsalted_dhke_separation
  ]
  review := .recorded
  scope := "Library-original separation in \
    CslibFrontier.Crypto.Models.AIROM.SaltedDHKE.Separation. \
    The zero-RO-query preprocessing adversary unsaltedDhkeTableAdversary stores the full table \
    (u, v) |-> H((), (u, v), dh u v) when |G x G -> R| <= 2^S and achieves exact distinguishing \
    advantage 1 - 1 / |R| against the unsalted (Salt = Unit) scheme, yielding \
    salted_vs_unsalted_dhke_separation at G = ZMod 3, g = 1, R = Bool, S = 9, T = 0 (>= 1/2 \
    unsalted vs < 1/4 salted with Salt = BitString 20)."
