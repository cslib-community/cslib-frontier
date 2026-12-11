/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Extractor.RTBounds

/-!
# Radhakrishnan–Ta-Shma disperser and extractor lower bounds

Result registry entry accompanying `CslibFrontier.Probability.Extractor.RTBounds`.
-/

open Cslib.Probability

register_result "radhakrishnan-tashma-extractor-lower-bounds" where
  title := "Radhakrishnan–Ta-Shma non-asymptotic disperser and seeded extractor lower bounds"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := RadhakrishnanTaShma2000,
      theorem := "Definitions 1.2–1.3, 1.6–1.7, Propositions 1.4, 1.8, Theorem 1.5(a) \
        (1 / M ≤ ε < 1 / 2 branch; eq. (2.2)), Theorem 1.9(a) \
        (0 < ε < 1 / 2; non-strict threshold), and Theorem 1.9(b) (K ≥ 131072 regime)",
      locator := "Author-hosted SIAM PDF RT.siam00.pdf \
        (SHA-256 14ebb0eb038656e4e7599d48253f6dcf9ce01d87efc6a72ee3632291100179dc, \
        SIAM J. Discrete Math. 13(1), 2–24, 2000): Def. 1.2 p. 3, Def. 1.3 & Prop. 1.4 \
        pp. 3–4, Thm. 1.5(a) p. 4 (§2.1 eq. (2.2) p. 6; App. A pp. 15–16), Defs. 1.6–1.7 & \
        Prop. 1.8 pp. 4–5, Thm. 1.9(a)–(b) p. 5 (§2.2.2 p. 8; §2.2.3 pp. 9–10)" }
  ]
  theorems := [
    isExtractor_isDisperser,
    disperser_choose_bound,
    disperser_seed_lower_bound_t,
    disperser_seed_lower_bound,
    extractor_seed_lower_bound,
    extractor_entropy_loss_lower_bound,
    extractor_entropy_loss_log_lower_bound
  ]
  corollaries := [
    strongExtractor_seed_lower_bound,
    strongExtractor_entropy_loss_lower_bound,
    strongExtractor_entropy_loss_log_lower_bound
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author reviewer pr-rev-s1 checked author-hosted SIAM PDF \
    RT.siam00.pdf (SHA-256 14ebb0eb038656e4e7599d48253f6dcf9ce01d87efc6a72ee3632291100179dc) \
    against RTBounds.lean and confirmed all cited definitions, propositions, theorem bounds, \
    and scope qualifiers at 5be64c9ada3ecb6a319758c372babaa0c9de8f53 \
    (https://github.com/cslib-community/cslib-frontier/pull/13685#issuecomment-7594399806). \
    Independent non-author reviewer schoppmp-rev-13685-r2 performed a delta source check on the \
    R1/R2 statement refinements ([Nonempty Seed]/[Nonempty Output], [DecidableEq Output] on \
    IsDisperser, and replacing htM with ε < 1 / 2 in disperser_seed_lower_bound over the full \
    1 / M ≤ ε < 1 / 2 branch) at 29492a59ef4a86c365be019d15e5e9b97d3e21ae \
    (https://github.com/cslib-community/cslib-frontier/pull/13685#pullrequestreview-6295510760)."
  scope := "Non-asymptotic finite-type disperser and seeded weak/strong extractor lower bounds \
    over explicit finite types Input (size N), Seed (size D), Output (size M). Uses non-strict \
    thresholds (≤) in IsDisperser and IsExtractor rather than RT's strict (<) thresholds, and \
    takes arbitrary K : ℕ for disperser bounds (deriving 2 ≤ K) and 1 ≤ K with k ≤ Real.logb 2 K \
    (i.e., 2 ^ k ≤ K) for extractor bounds. For dispersers, \
    disperser_choose_bound matches eq. (2.2) (N * C(M - D, t) ≤ (K - 1) * C(M, t)), while \
    disperser_seed_lower_bound proves D ≥ log (N / K) / (32 * ε) for the full 1 / M ≤ ε < 1 / 2 \
    branch via 1 ≤ ε * M, 2 * D ≤ M, and ε < 1 / 2 (disperser_seed_lower_bound_t retains \
    2 * (⌊ε * M⌋₊ + 1) ≤ M, forcing ε < ⌊M / 2⌋ / M; ε = 1 / 2 fails under non-strict \
    IsDisperser, and the ε > 1 / 2 branch of Theorem 1.5(a) and Theorem 1.5(b) remain open in \
    #13959). For extractors (Theorem 1.9(a)), extractor_seed_lower_bound proves \
    D ≥ log (N / K) / (864 * ε²) over the full open range 0 < ε < 1 / 2 assuming 2 * K ≤ N and \
    2 * D ≤ M (using Rademacher/KL change-of-measure for ε ≤ 1 / 16 and disperser_choose_bound \
    for 1 / 16 < ε < 1 / 2; ε = 1 / 2 fails under non-strict IsExtractor via ext x () = true with \
    D = 1, M = 2). For entropy loss (Theorem 1.9(b)), extractor_entropy_loss_lower_bound proves \
    M ≤ 262144 * K * D * ε² and extractor_entropy_loss_log_lower_bound proves \
    log₂ M ≤ k + log₂ D - 2 log₂ (1 / ε) + 19 under 4 * K ≤ N (respectively 8 * 2 ^ k ≤ N), \
    2 * D ≤ M, ε ≤ 1 / 2, and an added min-entropy floor 131072 ≤ K (respectively \
    131072 ≤ 2 ^ k; proves via Bernoulli symmetrization, Khintchine–Kahane, and Chebyshev rather \
    than §2.2.3's dual-graph proof). Strong-extractor bounds (strongExtractor_*) are proved as \
    corollaries via s ↦ (s, ext x s) assuming 2 ≤ M. Tracking issue #13959 covers lifting \
    131072 ≤ K and adding the ε > 1 / 2 and Theorem 1.5(b) regimes."
