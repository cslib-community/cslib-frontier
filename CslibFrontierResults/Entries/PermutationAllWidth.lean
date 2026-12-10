/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.PRG.RegularWidth4INW.PermutationAllWidth

/-! # All-width binary INW generator fools ordered permutation ROBPs -/

register_result "inw-all-width-permutation-robp" where
  title := "All-width binary INW generator fools ordered permutation ROBPs with length-free error"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := KNP2011,
      theorem := "Theorem 8 (Main Theorem) and Section 1.3 (permutation ROBPs)",
      locator := "ECCC TR10-113, Section 1.3 (p. 5) and Section 3 Theorem 8 (pp. 11–13)" }
  ]
  theorems := [
    Cslib.Crypto.PRG.RegularWidth4INW.PermBlock.sum_sqrt_normSq_drop_le,
    Cslib.Crypto.PRG.RegularWidth4INW.spineReplacement_perm,
    Cslib.Crypto.PRG.RegularWidth4INW.inw_fools_permutation_robp,
    Cslib.Crypto.PRG.RegularWidth4INW.inw_fools_permutation_robp_bool
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author source verification against ECCC TR10-113; \
    not human review."
  scope := "Proves via a representation-theory-free orbit co-rank double induction directly on \
    Fin W that the classical binary INW generator (over any INW.Tower with spectral expansion \
    λ ≤ permLambdaMax W) fools ordered width-W permutation ROBPs (W ≥ 2) of any length n ≤ 2 ^ r \
    with length-free error |A| (W - |A|) permConst W * λ. Unlike KNP2011's approximate-convolution \
    proof over G = S_W (constants in |G| = W!), the orbit co-rank proof operates directly on \
    Fin W for every W ≥ 2. Scope is distributional fooling against ReadOnceProgram (2 ^ r) \
    (Fin W) Bool (no explicit expander instantiation or linear-space Turing-machine evaluation \
    certificate is proved here, matching PRG/INW.lean). Original INW generator citation \
    ImpagliazzoNisanWigderson1994 (STOC 1994, pp. 356–364) is paywalled and cited as background \
    only; permutation ROBP result verified firsthand against KNP2011 (ECCC TR10-113)."
