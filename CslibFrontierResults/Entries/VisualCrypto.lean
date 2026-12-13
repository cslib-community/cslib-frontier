/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.SecretSharing.VisualCrypto

/-!
# Collected results: Naor–Shamir visual cryptography
-/

register_result "naor-shamir-two-of-n-visual-crypto" where
  title := "Naor–Shamir (2, n) threshold visual cryptography scheme"
  topic := "cryptography"
  sources := [
    { paper := NaorShamir1994,
      theorem := "(2, n) threshold construction (§3)",
      locator := "§3, 14-page author's copy (vis.pdf); LNCS 950 pagination unverified" }
  ]
  theorems := [Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.twoNScheme_isThreshold]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by claude-review-d07b757e (2026-12-04) \
    against the 14-page author's copy (vis.pdf, Definition 2.1 and §3), opening VisualScheme, \
    VisualScheme.shareDist, stackRow, stackWeight, IsThresholdVisualScheme, and twoNScheme, in \
    https://github.com/cslib-community/cslib-frontier/pull/10092#issuecomment-7405536481."
  scope := "Column-permutation visual cryptography scheme twoNScheme n with pixel expansion \
    m = n and contrast l = 1 < h = 2 for all n ≥ 2 (specializing to (2, 2) at n = 2). \
    Under IsThresholdVisualScheme (Definition 2.1, h = d, l = d - αm): basis collections are \
    fixed to uniform random column permutations of S0 and S1 (PMF.map); contrast bounds \
    quantify over all Q with k ≤ Q.card; perfect visual security equates forbidden-subset \
    marginal PMFs."

register_result "naor-shamir-k-of-k-visual-crypto" where
  title := "Naor–Shamir (k, k) threshold visual cryptography scheme"
  topic := "cryptography"
  sources := [
    { paper := NaorShamir1994,
      theorem := "Construction 2 and Lemma 4.2",
      locator := "§4.2, Construction 2 and Lemma 4.2, 14-page author's copy (vis.pdf); \
        LNCS 950 pagination unverified" }
  ]
  theorems := [Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.kkScheme_isThreshold]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by claude-review-d07b757e (2026-12-04) \
    against the 14-page author's copy (vis.pdf, Definition 2.1 and §4.2 Construction 2 / \
    Lemma 4.2), opening VisualScheme, VisualScheme.shareDist, stackRow, stackWeight, \
    IsThresholdVisualScheme, and kkScheme, in \
    https://github.com/cslib-community/cslib-frontier/pull/10092#issuecomment-7405536481."
  scope := "Column-permutation visual cryptography scheme kkScheme k' for k = k' + 1 \
    participants, pixel expansion m = 2 ^ k', and contrast l = 2 ^ k' - 1 < h = 2 ^ k' \
    (relative contrast α = 1 / 2 ^ k'), built from even-weight (S0) and odd-weight (S1) binary \
    vectors of length k' + 1. Uses the IsThresholdVisualScheme conventions (uniform column \
    permutations of single basis matrices via PMF.map, and k ≤ Q.card contrast bounds); general \
    (k, n) schemes for 2 < k < n and general monotone access structures remain unformalized."
