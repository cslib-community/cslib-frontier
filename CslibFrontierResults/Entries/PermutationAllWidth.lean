/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.PRG.RegularWidth4INW.PermutationAllWidth

/-! # Distributional all-width binary INW generator for ordered permutation ROBPs -/

register_result "inw-all-width-permutation-robp" where
  title := "Distributional all-width binary INW generator fooling ordered permutation ROBPs with \
    length-free error"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := KNP2011,
      theorem := "Theorem 8 (Main Theorem) and Section 1.3 (permutation ROBPs)",
      locator := "ECCC TR10-113, Section 1.3 (pp. 5–6) and Section 3 Theorem 8 (pp. 11–13)" }
  ]
  theorems := [
    Cslib.Crypto.PRG.RegularWidth4INW.spineReplacement_perm,
    Cslib.Crypto.PRG.RegularWidth4INW.inw_fools_permutation_robp,
    Cslib.Crypto.PRG.RegularWidth4INW.inw_fools_permutation_robp_bool
  ]
  review := .agentReviewed
  reviewNote := "Independent automated agent source check (not human review) on 2026-12-10 \
    against ECCC TR10-113 (preliminary version, July 16, 2010, SHA-256 \
    1a8b1a383b6d4b362246e1afc01ca6cdd10db19fde22fb3f247b529cae4409d9; Abstract p. 1, Section 1.1 \
    pp. 2–3, Section 1.3 pp. 5–6, Section 3.1–3.2 pp. 10–13) and all referenced Lean definitions \
    in https://github.com/cslib-community/cslib-frontier/pull/13607#issuecomment-7583296095."
  scope := "Proves via a representation-theory-free orbit co-rank double induction directly on \
    Fin W that the classical binary INW generator over any abstract INW.Tower with spectral \
    expansion lam ≤ permLambdaMax W fools ordered width-W permutation ROBPs (W ≥ 2) of any \
    length n ≤ 2 ^ r with length-free error |A| (W - |A|) permConst W * lam (with \
    permConst W * permLambdaMax W = 1 / (16 W⁴ (W - 1)) < 1). KNP2011 Theorem 8 bounds the full \
    group-product ℓ²-distribution ‖Rnd_w - D_w^Γ‖₂ ≤ δ on any finite group G (|G| ≥ 4, embedding \
    |G| ≤ 3 into S_3; with explicit expanders, O(log n · (|G|¹² + log(1/δ))) seed length, and \
    linear-space evaluation), whereas inw_fools_permutation_robp proves state-acceptance and \
    transition-entry distributional fooling directly on Fin W (Section 1.3's permutation-ROBP \
    problem; full-group fooling for any finite group G follows at width W = |G| per Section 1.3, \
    p. 6) with W^{O(W)} width constant and no explicit expander instantiation or linear-space \
    Turing-machine evaluation certificate (matching PRG/INW.lean). Original INW generator citation \
    ImpagliazzoNisanWigderson1994 (STOC 1994, pp. 356–364) is paywalled and cited as background \
    only."
