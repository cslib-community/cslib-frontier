/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Falcon.QROM.GPVTrapdoor
public import CslibFrontier.Crypto.Computational.Falcon.QROM.RenyiTrapdoorLoss
public import CslibFrontier.Crypto.Computational.Falcon.QROM.HashAndSignQROM
public import CslibFrontier.Crypto.Computational.Falcon.QROM.FalconEUFCMA

/-!
# FALCON Hash-and-Sign Security in the Quantum Random Oracle Model

Umbrella module re-exporting the two-layer QROM security formalization of FALCON following
[JacksonMiller2026] (*Bounding the Security of the FALCON Signature Scheme in the Quantum Random
Oracle Model*, IACR ePrint 2026/3034 / `arXiv:2611.33666v2`):

## Layer A: Generic GPV Hash-and-Sign QROM Reduction and Rényi Loss

* `CslibFrontier.Crypto.Computational.Falcon.QROM.GPVTrapdoor`: abstract salted hash-and-sign
  relation (`GPVSignatureSpec`), ideal and trapdoor-free `Sign` / `Sign^+` signing oracles
  (Figure 2), and the exact acceptance-rate variation bound (Lemmas 5–6).
* `CslibFrontier.Crypto.Computational.Falcon.QROM.RenyiTrapdoorLoss`: finite-support Rényi
  divergence lift (`renyiOrderTwo_prob_le`, `renyi_prob_le_of_div_le`), adaptive multi-query
  product-distribution divergence chain (`renyiDiv_pi_le_pow`, `renyi_multiQuery_loss_le`),
  and Klein / FALCON discrete Gaussian sampler Rényi-to-SD bounds (Lemma 4; [Prest2017]).
* `CslibFrontier.Crypto.Computational.Falcon.QROM.HashAndSignQROM`: QROM subset-search
  reprogramming barrier (Definitions 19–20, Lemma 3), Measure-and-Reprogram and salted
  hash-and-sign trapdoor-free simulation (Lemmas 7, 11–13), and the generic QROM EUF-CMA bound
  (Theorem 1, Eq. (27)).

## Layer B: FALCON Instantiation, NTRU/RISIS Reductions, and Concrete Parameters

* `CslibFrontier.Crypto.Computational.Falcon.QROM.FalconEUFCMA`: NTRU trapdoor unimodular
  kernel equivalence (Lemmas 8–9) bridged to `Cslib.Crypto.Falcon.SigningRelation` and
  `Cslib.Crypto.Falcon.falconVerificationMatrix`, FALCON RISIS / NTRU games and exact `PMF`-level
  ISIS ↔ SIS reductions (Lemma 14), FALCON QROM EUF-CMA, key-recovery, and sEUF-CMA theorems
  (Theorem 1, Sections 4.2.1–4.2.2), NIST/JM26 concrete parameter witnesses (`falcon512`,
  `falcon1024`, `jm26SL1`, `jm26SL45`), and Section 4.3.3 threshold inequalities
  (Eqs. (79)–(85), Tables 1–2).

## References

* [JacksonMiller2026] Kelsey A. Jackson and Carl A. Miller, *Bounding the Security of the FALCON
  Signature Scheme in the Quantum Random Oracle Model*, IACR ePrint 2026/3034 /
  `arXiv:2611.33666v2` (revised 2026-12-14).
* [Prest2017] Thomas Prest, *Sharpening the Security Proof of NTRU-based Signature Schemes*,
  ASIACRYPT 2017 (bibliographic metadata only; locator not verified).
* [BhaumikHuang2026] Ritam Bhaumik and Yu-Hsuan Huang, *Indistinguishability Lifting for Keyed
  Oracles, Compressed Ideal Cipher, and More Applications*, IACR ePrint 2026/2324 (bibliographic
  metadata only; locator not verified).
-/
