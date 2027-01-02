/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE

/-!
# Collected results: Salted random-oracle inner-product functional encryption in BF-ROM and AI-ROM
-/

register_result "airom-salted-inner-prod-fe-defs" where
  title := "Salted random-oracle DDH-based IPFE correctness and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedInnerProdFE.saltedIPFEDecrypt_encrypt,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.saltedIPFEDecrypt_encrypt_wrong_salt,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.isQueryBounded_saltedIPFEExp,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.isQueryBounded_saltedIPFEPreHitExp,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.isQueryBounded_saltedIPFEDDHRealExp,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.isQueryBounded_saltedIPFEDDHRandExp
  ]
  corollaries := []
  review := .recorded
  scope := "Library-original formalization inspired by Abdalla-Bourse-De Caro-Pointcheval \
    (PKC 2015) of a salted random-oracle DDH-based inner-product functional encryption scheme \
    over an additive F-module (G, g) of vector dimension ell with domain-separated salted RO mask \
    H : Salt x ((Fin ell -> G) x G) x Fin ell -> G. Covers exact inner-product decryption \
    correctness recovering dotProduct y x * g, wrong-salt mismatch identity, selective IND-CPA \
    experiments with up to q adaptive pre- and post-challenge admissible functional key queries, \
    pre-challenge mask-hitting experiment, trapdoor-free DDH target games, and query-count bounds \
    (using OracleComp.pi from Oracle/Vector.lean and latchHandler from Oracle/Latch.lean)."

register_result "airom-salted-inner-prod-fe-zero-query" where
  title := "Unconditional T = 0 BF-ROM selective IND-CPA bound for salted IPFE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedInnerProdFE.bfrom_saltedIPFE_zero_le
  ]
  corollaries := []
  review := .recorded
  scope := "Unconditional T = 0 (P, 0)-BF-ROM selective IND-CPA bound \
    P / (|Salt| * |F| ^ (ell + 1)) for salted RO IPFE via \
    Cslib.Crypto.AIROM.toPMF_bind_plantOracle (from SaltedSlice.lean; no DDH assumption, no \
    bound on q, and no g != 0 requirement)."

register_result "airom-salted-inner-prod-fe-bfrom" where
  title := "BF-ROM pre-hit and selective DDH bounds for salted IPFE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedInnerProdFE.bfrom_saltedIPFEPreHit_le,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.saltedIPFEDDHRealGame_eq_bfrom,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.saltedIPFEDDHRandGame_false_eq_true,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.bfrom_saltedIPFE_le,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.bfrom_saltedIPFE_le_of_ddh_le
  ]
  corollaries := []
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM bounds for salted RO IPFE: unconditional (P, T)-BF-ROM \
    pre-challenge mask-hitting bound (q + 2) * T / |F| via Oracle.Latch.sum_predHitProb_le; and \
    exact real/random DDH hybrid identities reducing selective IND-CPA to the trapdoor-free DDH \
    target games saltedIPFEDDHRealGame and saltedIPFEDDHRandGame (intermediate reduction step \
    without adversary efficiency class or reduction efficiency certificate; see #25914; standalone \
    computational DDH security remains open, and for T >= 1 bounding the target games requires \
    P < |F|)."

register_result "airom-salted-inner-prod-fe-airom-bounds" where
  title := "AI-ROM presampling bounds, pure-ROM corollaries, and asymptotic lifts for salted IPFE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedInnerProdFE.airom_saltedIPFE_zero_queries_le,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.airom_saltedIPFE_zero_zero_eq_zero,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.airom_saltedIPFEPreHit_le,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.airom_saltedIPFE_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.airom_saltedIPFE_zero_advice_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.negligible_airom_saltedIPFE_zero_queries,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.negligible_airom_saltedIPFEPreHit,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.negligible_airom_saltedIPFE_of_ddh_le
  ]
  corollaries := []
  review := .recorded
  scope := "Concrete (S, T)-AI-ROM bounds, junk-free S = 0 pure-ROM corollaries, and sharp \
    Filter.Eventually Negligible lifts. Unconditional T = 0 asymptotic IND-CPA security holds via \
    AIROM.PolyLift.negligible_of_airom_poly whenever ell is polynomially bounded and \
    S n / (|Salt n| * |F n| ^ (ell n + 1)) is negligible (no DDH assumption, no g n != 0 \
    requirement, and no bound on q). Unconditional pre-challenge mask-hitting bound \
    (q + 2) * T / |F| holds directly for every S >= 0 with no presampling budget or slack, giving \
    negligibility whenever ((q n + 2) * T n) / |F n| is negligible and g n != 0. For T >= 1, the \
    selective IND-CPA theorems hold over any [CommRing F] as intermediate reduction steps \
    conditioned directly on saltedIPFEDDHRealGame vs saltedIPFEDDHRandGame (with hDDHZero in \
    negligible_airom_saltedIPFE_of_ddh_le bounded once against eps_ddh 0, requiring no polynomial \
    bounds on q/T/ell or S/denom) without an adversary efficiency class or reduction efficiency \
    certificate (see #25914); computational DDH security remains open, and for T >= 1 hDDHBound \
    requires P_d(n) < |F n|. Includes closed T = 1 concrete (ZMod 257) and asymptotic (prime-order \
    ZMod (p n)) non-vacuity witnesses."

register_result "airom-salted-inner-prod-fe-unsalted-separation" where
  title := "Unsalted preprocessing attack and salted separation for inner-product FE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedInnerProdFE.advantage_unsaltedIPFEAttack_eq_one,
    Cslib.Crypto.AIROM.SaltedInnerProdFE.salted_vs_unsalted_inner_prod_fe_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedInnerProdFE.isQueryBounded_unsaltedIPFEAttackAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing adversary unsaltedIPFEAttackAdversary stores the \
    coordinate-0 mask table for Salt = Unit and achieves exact selective IND-CPA advantage 1 \
    whenever |G| ^ (|G| ^ (ell + 1)) <= 2 ^ S and 0 < ell. Yields the concrete ZMod 2 (ell = 2, \
    q = 1, T = 0, S = 8) separation witness (exists 0-query A with advantage 1 unsalted vs \
    every 0-query B having advantage < 1 / 4 with Salt = BitString 10), \
    plus negative witnesses for saltedIPFEPreHitExp/Game (= 1) and saltedIPFEDDHReal/Rand \
    (= 1 vs = 1 / 2, advantage > 0)."
