/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Nepomnjascii

/-!
# Collected results: Nepomnjascii's theorem
-/

register_result "nepomnjascii-tisp-alternating-linear-time" where
  title := "Nepomnjascii's theorem: polynomial time and sublinear space within \
    constant-alternation linear time"
  topic := "structural complexity"
  sources := [
    { paper := Nepomnjascii1970,
      theorem := unverified,
      locator := unverified },
    { paper := FortnowVanMelkebeek2000,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.TISP_subset_SigmaKTIME_linear_of_sublinear_space,
    Cslib.Complexity.TISP_subset_ATIME_linear_of_sublinear_space
  ]
  corollaries := [
    Cslib.Complexity.TISP_subset_SigmaKTIME_linear_of_rpow
  ]
  review := .recorded
  scope := "Native multi-tape Turing machines (TISP encBits) and alternating multi-tape machines \
    (SigmaKTIME, ATIME over encBits). For every natural k and real ε > 0 (without requiring \
    ε < 1), TISP_subset_SigmaKTIME_linear_of_sublinear_space proves \
    TISP((n + 1)^k, ⌊n^(1 - ε)⌋₊) ⊆ SigmaKTIME c encBits id for a constant c depending on k and \
    ε, and TISP_subset_ATIME_linear_of_sublinear_space embeds the same class into native linear \
    alternating time ATIME encBits id via SigmaKTIME_id_subset_ATIME. The quantitative \
    rational-exponent form TISP_subset_SigmaKTIME_linear_of_rpow proves \
    TISP encBits t s ⊆ SigmaKTIME (2 * (2 * q * k + 2 * q + 2)) encBits id whenever \
    t n ≤ C * (n + 1)^k and s n ^ q ≤ C * (n + 1)^r with r < q. Exact theorem numbers and \
    locators in Nepomnjascii1970 and FortnowVanMelkebeek2000 are marked unverified pending \
    direct inspection of the primary PDFs."
