/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.PaturiPudlakZaneIsolation

/-!
# Deterministic PPZ prefix-free coding, seed decoding, and covering-code k-SAT bounds

Result registry entries accompanying `PaturiPudlakZaneIsolation.lean`.
-/

register_result "ppz-prefix-free-coding-and-det-seed-round" where
  title := "PPZ prefix-free isolation coding, single-permutation seed cover, and deterministic \
    Word-RAM seed round"
  topic := "SAT and exponential algorithms"
  sources := [
    { paper := PPZ1997, theorem := unverified, locator := unverified },
    { paper := PaturiPudlakZane1999,
      theorem := "Lemma 1, Fact 3, Lemma 8, Theorem 9",
      locator := "CJTCS 1999(11), Section 2, Lemma 1 (pp. 5–6) & Fact 3 (p. 7); Section 4.1, \
        Lemma 8 & Theorem 9 (pp. 12–13)" }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.isPrefixFree_ppzCodeword,
    Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.kraft_sum_two_pow_neg_unforced_le_one,
    Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.card_seed_fiber_eq,
    Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.exists_perm_seed_cover_general_ksat,
    Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.detSeedRoundCode_spec
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b against \
    PaturiPudlakZane1999 CJTCS PDF (SHA-256 711b4dd4); PPZ1997 paywalled/unverified; \
    not human review."
  scope := "CNF formulas over Fin n. Proves prefix-freeness of variable-length PPZ codewords on \
    satisfying assignments (isPrefixFree_ppzCodeword) and the Kraft inequality \
    ∑_σ 2^(-unforcedCount φ π σ) ≤ 1 (kraft_sum_two_pow_neg_unforced_le_one), exact seed fiber \
    size 2 ^ |φ.forced π.symm σ| for deterministic n-bit seed decoding (card_seed_fiber_eq), \
    existence of a single permutation covering at least 2^(n / k) satisfying seeds for any \
    satisfiable k-CNF with k ≥ 1 (exists_perm_seed_cover_general_ksat), and a zero-rand \
    Cslib.WordRAM deterministic seed-decoder round executing ppzSeedDecode and clause verification \
    within n * (28 * E + 35) + 12 * E + 15 instructions (detSeedRoundCode_spec)."

register_result "greedy-covering-code-ksat-leaf-bound" where
  title := "Greedy Hamming covering code size and combinatorial (2 - 2/(k+1))^n k-SAT \
    search-tree leaf bound"
  topic := "SAT and exponential algorithms"
  sources := [
    { paper := DantsinEtAl2002, theorem := unverified, locator := unverified },
    { paper := Chvatal1979, theorem := unverified, locator := unverified },
    { paper := WilliamsonShmoys2011,
      theorem := "Theorem 1.12",
      locator := "The Design of Approximation Algorithms (web ed. 2011), Section 1.6, \
        Algorithm 1.2 & Theorem 1.12, pp. 25–26" }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.length_greedyCoveringCode_le_harmonic,
    Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.length_greedyCoveringCode_le,
    Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.coveringCodeKSAT_complete_iff,
    Cslib.Algorithms.WordRAM.PaturiPudlakZaneIsolation.coveringCodeKSAT_leaves_le
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b against \
    WilliamsonShmoys2011 web PDF (SHA-256 f890311c); DantsinEtAl2002 & Chvatal1979 \
    paywalled/unverified; not human review."
  scope := "Global greedy set-cover Hamming covering code over {0, 1}^n (greedyCoveringCode) with \
    size at most H(ballSize n r) · 2^n / ballSize n r ≤ (1 + n ln 2) · 2^n / ballSize n r, paired \
    with deterministic depth-⌊n / (k + 1)⌋ Hamming-ball search (coveringCodeKSAT) whose \
    post-construction search-tree leaf count is bounded by \
    3 (n + 1) (1 + n ln 2) (2 - 2 / (k + 1))^n for k-CNF formulas with k ≥ 1. Certifies only the \
    combinatorial post-construction leaf count, not a Cslib.WordRAM or Turing-machine total \
    runtime: greedyCoveringCode runs globally over all 2^n points (> 2^(2n) work) rather than the \
    block-partitioned code construction of Dantsin et al. (2002)."
