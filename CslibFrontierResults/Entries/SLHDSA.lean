/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.SLHDSA.Hypertree.Verify
import CslibFrontier.Crypto.Primitives.SLHDSA.XMSS.PublicKeyFromSignature

/-!
# Collected results: SLH-DSA (FIPS 205) hypertree and XMSS verification correctness
-/

register_result "slhdsa-fips205-hypertree-verify" where
  title := "SLH-DSA (FIPS 205 Algorithm 13) hypertree verification accepts every valid d-layer \
    XMSS authentication path"
  topic := "cryptography"
  sources := [
    { paper := NISTFIPS205,
      theorem := "Algorithm 13 (ht_verify)",
      locator := "Section 7.2, Algorithm 13" }
  ]
  theorems := [
    Cslib.Crypto.SLHDSA.Hypertree.htVerify_eq_true_iff,
    Cslib.Crypto.SLHDSA.Hypertree.htVerify_eq_true_of_validPath
  ]
  corollaries := [
    Cslib.Crypto.SLHDSA.XMSS.xmssPkFromSig_eq_treeRoot
  ]
  scope := "Specification-level algebraic correctness of NIST FIPS 205 hypertree verification \
    (htVerify, Algorithm 13) over all 12 standardized SHA2 and SHAKE parameter sets (128/192/256, \
    s/f): htVerify_eq_true_iff characterizes acceptance as exact equality between the \
    reconstructed top-layer XMSS root and pkRoot, and htVerify_eq_true_of_validPath proves \
    acceptance for any signature whose d layers reconstruct the leaf WOTS+ public key and \
    sibling authentication paths along the active path (idxTree, idxLeaf), building on \
    single-tree XMSS reconstruction (xmssPkFromSig_eq_treeRoot). Covers specification \
    correctness of the verification path; asymptotic EUF-CMA unforgeability of full SLH-DSA is \
    not yet formalized."
