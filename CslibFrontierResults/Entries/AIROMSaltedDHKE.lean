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
  title := "BF-ROM and AI-ROM session-key indistinguishability of salted hashed-Diffie-Hellman"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedDhke_le_hit,
    Cslib.Crypto.AIROM.saltedDhkeHit_le_mul_cdh,
    Cslib.Crypto.AIROM.bfrom_saltedDhke_le_cdh,
    Cslib.Crypto.AIROM.bfrom_saltedDhke_le_finiteCdh,
    Cslib.Crypto.AIROM.airom_saltedDhke_le_hit,
    Cslib.Crypto.AIROM.airom_saltedDhke_le_cdh,
    Cslib.Crypto.AIROM.airom_saltedDhke_le_hit_sqrt,
    Cslib.Crypto.AIROM.airom_saltedDhke_le_cdh_sqrt,
    Cslib.Crypto.AIROM.negligible_airom_saltedDhke,
    Cslib.Crypto.AIROM.negligible_airom_saltedDhke_of_cdh
  ]
  corollaries := [
    Cslib.Crypto.AIROM.airom_saltedDhke_le_zero_query
  ]
  review := .recorded
  scope := "Library-original formalization of salted hashed-Diffie-Hellman key exchange \
    (K = H(a, x * g, y * g, (x * y) * g)) over a ZMod q-module G with injective scalar map \
    c |-> c * g in CslibFrontier.Crypto.Models.AIROM.SaltedDHKE.{Defs,Security}. Using domain \
    Salt x (G x G) x G and resampling the unfixed challenge coordinate via \
    BitFixingOracle.toPMF_bind_update_uniform and identicalUntilBad_latchHandler yields the tight \
    (P, T)-BF-ROM bound P / (|Salt| * q^2) + Pr[saltedDhkeHitExp] (bfrom_saltedDhke_le_hit) and \
    the query-extraction reduction saltedDhkeHit_le_mul_cdh to saltedDhkeExtractCdhExperiment \
    (running saltedDhkeCdhExperiment on saltedDhkeToCdh) and averaged \
    saltedDhkeFiniteCdhExperiment (definitionally Cslib.Crypto.cdhAdvantage on \
    saltedDhkeToFiniteCdh) (bfrom_saltedDhke_le_cdh, bfrom_saltedDhke_le_finiteCdh). Lifting \
    through airom_to_bfrom_distinguish_exp_of_le yields linear and balanced square-root \
    (S, T)-AI-ROM bounds and asymptotic Negligible corollaries without any lower-bound hypothesis \
    on |Salt n|."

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
