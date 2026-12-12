/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.AMDCode
import CslibFrontier.Crypto.Protocols.SecretSharing.AMD

/-!
# Collected results: Algebraic Manipulation Detection (AMD) codes and LSSS compilation
-/

register_result "cdfpw08-polynomial-amd-code" where
  title := "Systematic polynomial AMD code construction over finite fields"
  topic := "cryptography"
  sources := [
    { paper := CramerDodisFehrPadroWichs2008,
      theorem := "Theorem 2",
      locator := "EUROCRYPT 2008, LNCS 4965, Section 2.1, pp. 476–477 (with Definition 1, p. 475)" }
  ]
  theorems := [Cslib.Crypto.Primitives.AMDCode.cdfpwAMD_isStrongAMDNonBot]
  review := .agentReviewed
  reviewNote := "reviewer-jetski-a29a-12797-r2 checked Definition 1 (p. 475) and Section 2.1 / \
    Theorem 2 (pp. 476–477) of CDFPW08.pdf (LNCS 4965, \
    https://homepages.cwi.nl/~fehr/mypapers/CDFPW08.pdf) against AMDCode, SystematicAMDCode, \
    IsStrongAMDNonBot, IsStrongAMD, cdfpwTag, cdfpwAMD, cdfpwCoordEquiv, and cdfpwVecAMD at \
    33db0c9e76 in \
    https://github.com/cslib-community/cslib-frontier/pull/12797#issuecomment-7531654137."
  scope := "For every finite integral domain F (equivalent to a finite field by Wedderburn's \
    theorem) and d : ℕ with ((d + 2 : ℕ) : F) ≠ 0 (matching p ∤ d + 2), the systematic code \
    cdfpwAMD F d mapping s : Fin d → F to (s, x, x^(d+2) + ∑ i, s i * x^(i+1)) for uniform \
    x ← U(F) satisfies the strict non-⊥ property IsStrongAMDNonBot ((d + 1) / |F|), rejecting \
    every nonzero additive offset Δ ≠ 0 except with probability at most (d + 1) / |F|. \
    Theorem 2's Definition 1 IsStrongAMD ((d + 1) / |F|) bound follows immediately via \
    IsStrongAMDNonBot.isStrongAMD. The tag-size remark ω = 2 log q is reflected structurally by \
    the codeword group (Fin d → F) × F × F (cardinality |F|^(d+2) vs |F|^d) rather than as a \
    separate Real.log equality. Randomized encoding is modeled semantically via PMF."

register_result "cdfpw08-lsss-amd-cheater-detection" where
  title := "Compiling linear secret sharing with an AMD code gives δ-robust (cheater-detecting) \
    secret sharing"
  topic := "cryptography"
  sources := [
    { paper := CramerDodisFehrPadroWichs2008,
      theorem := "Theorem 3",
      locator := "EUROCRYPT 2008, LNCS 4965, Section 3, pp. 478–479 (with Definition 4, p. 478)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.SecretSharing.AMD.linearAMD_cheaterDetecting_core,
    Cslib.Crypto.Protocols.SecretSharing.AMD.shamirAMD_cheaterDetecting,
    Cslib.Crypto.Protocols.SecretSharing.AMD.mspAMD_cheaterDetecting,
    Cslib.Crypto.Protocols.SecretSharing.AMD.accessSchemeAMD_cheaterDetecting
  ]
  review := .agentReviewed
  reviewNote := "reviewer-jetski-a29a-12797-r2 checked Section 3, Definition 4 (p. 478), and \
    Theorem 3 (pp. 478–479) of CDFPW08.pdf (LNCS 4965, \
    https://homepages.cwi.nl/~fehr/mypapers/CDFPW08.pdf) against linearAMD_cheaterDetecting_core, \
    tamperShares, shareOffset, shamirAMD_*, mspAMD_*, and AccessScheme at 33db0c9e76 in \
    https://github.com/cslib-community/cslib-frontier/pull/12797#issuecomment-7531654137."
  scope := "Composing any additive group AMDCode S G satisfying IsStrongAMD δ with any linear \
    secret sharing scheme over G whose reconstruction on a fixed qualified coalition A is additive \
    and whose view on an unauthorized coalition I is secret-independent (instantiated for Shamir \
    threshold sharing, MonotoneSpanProgram LSSS, and source-class AccessScheme) yields bounded \
    forgery probability Pr[Recover*(S̃) ∉ {s, ⊥}] ≤ δ against any unbounded randomized \
    static-corruption, share-dependent (non-rushing) adversary adv quantified after s. Deviations: \
    (a) CDFPW08 Definition 4 allows absent honest shares (⊥) inside a single global Recover \
    vector, whereas these Lean statements fix a qualified participating coalition A (matching §3, \
    p. 478); (b) CDFPW08 calls Definition 4 / Theorem 3 'δ-robust secret sharing', whereas \
    AMD.lean uses 'cheater-detecting' to distinguish it from the original order-independent \
    honest-majority recovery (robustShamirReconstructUnique, motivated by §3, p. 479)."
