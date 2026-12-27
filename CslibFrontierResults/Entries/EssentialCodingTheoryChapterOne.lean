/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.BinaryErasureDecoding
import CslibFrontier.Foundations.Data.Code.ErasureDistance
import CslibFrontier.Foundations.Data.Code.ElementaryBinaryCodes
import CslibFrontier.Foundations.Data.Code.FamilyLimits
import CslibFrontier.Foundations.Data.Code.Hamming74
import CslibFrontier.Foundations.Data.Code.SpherePacking
import CslibFrontier.GameTheory.HatGuessing

/-!
# Results from the first chapter of Essential Coding Theory

The chapter audit in `results/guruswami-rudra-sudan-2025.md` maps the definitions, algorithms,
theorems, and exercises individually, including corrections to the printed statements.
-/

register_result "grs-worst-case-distance-thresholds" where
  title := "Distance thresholds for errors and erasures"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Proposition 1.4.2 and Remark 1.4.3",
      locator := "§1.4, pp. 13–15" }]
  theorems := [
    Cslib.Code.correctsErrors_iff,
    Cslib.Code.detectsErrors_iff,
    Cslib.Code.correctsErasures_iff,
    Cslib.Code.correctsErrors_exactly_iff]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft \
    and the Lean statements at 79e45d4420. The six-point record is in the pull request \
    description at https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "Correction of t substitutions requires distance greater than 2t. Detection of t \
    substitutions and correction of t erasures require distance greater than t. The Lean \
    equivalences give distance lower bounds, and the exact-distance corollary uses \
    maximality of the correction budget. Correction uses a total decoder with codewords \
    as messages."

register_result "grs-repetition-parity" where
  title := "Decoding binary repetition and detecting errors by parity"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Propositions 1.3.9 and 1.3.10",
      locator := "§1.3.1, pp. 10 and 12" }]
  theorems := [Cslib.Code.repetitionDecodeThree_eq, Cslib.Code.parityDetector_eq_true_iff]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft \
    and the Lean statements at 79e45d4420. The six-point record is in the pull request \
    description at https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "The three-copy encoder repeats each message bit in its own row. Row-wise majority \
    recovers the message from one substitution. A parity check on a word transmitted \
    with even parity accepts exactly when the number of flipped bits is even."

register_result "grs-systematic-hamming-743" where
  title := "The systematic seven-bit Hamming code"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Proposition 1.5.2",
      locator := "§1.5, p. 16" }]
  theorems := [Cslib.Code.minDist_range_hamming74Encode]
  corollaries := [Cslib.Code.card_range_hamming74Encode]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft \
    and the Lean statements at 79e45d4420. The six-point record is in the pull request \
    description at https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "The encoder sends four message bits followed by the three printed parity checks. Its \
    image has sixteen words and minimum distance exactly three."

register_result "grs-logarithmic-hamming-bound" where
  title := "Hamming sphere-packing bound in dimension form"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Theorems 1.6.2 and 1.7.2",
      locator := "§§1.6–1.7, pp. 19 and 21" }]
  theorems := [
    Cslib.Code.dimension_le_sub_logb_hammingVolume,
    Cslib.Code.dimension_le_sub_logb_of_three_le_minDist]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft \
    and the Lean statements at 79e45d4420. The six-point record is in the pull request \
    description at https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "For a nonempty code over a finite alphabet of size at least two, the base-alphabet \
    logarithm of the number of codewords is at most the block length minus the logarithm \
    of the ball volume at radius floor((d-1)/2), for any positive lower bound d on \
    distance."

register_result "grs-hamming-family-limits" where
  title := "Limiting rate and relative distance of binary Hamming codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Binary Hamming family after Definition 1.8.1",
      locator := "§1.8, pp. 22–23" }]
  theorems := [Cslib.Code.hammingCode_hasAsymptoticParameters]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft \
    and the Lean statements at 79e45d4420. The six-point record is in the pull request \
    description at https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "The full binary Hamming codes, indexed starting at length three, have strictly \
    increasing block lengths, limiting rate one and limiting relative distance zero."

register_result "grs-binary-hat-guessing" where
  title := "Optimal binary hat guessing at Hamming lengths"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercise 1.18",
      locator := "§1.9, pp. 25–26" }]
  theorems := [
    Cslib.HatGuessing.exists_half_le_probability,
    Cslib.HatGuessing.exists_strategy_iff_exists_graph,
    Cslib.HatGuessing.probability_winningSink_le,
    Cslib.HatGuessing.exists_probability_eq_of_hamming_length]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft \
    and the Lean statements at 79e45d4420. The six-point record is in the pull request \
    description at https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "For independent fair hats, a strategy uses only the other players’ bits. The \
    achievable probabilities equal the sink probabilities of directed subgraphs of the \
    hypercube. One fixed player can attain one half. Every strategy wins with \
    probability at most n/(n+1), and the Hamming code attains this at lengths n = 2^m - \
    1."

register_result "grs-binary-errors-and-erasures" where
  title := "Binary errors-and-erasures decoding via two fillings"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercise 1.8(2)",
      locator := "§1.9, p. 25" }]
  theorems := [Cslib.WordRAM.BinaryErasureDecoding.program_exec_decode]
  corollaries := [
    Cslib.Code.eq_of_errors_and_erasures_lt_minDist,
    Cslib.WordRAM.BinaryErasureDecoding.program_exec]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft \
    and the Lean statements at 79e45d4420. The six-point record is in the pull request \
    description at https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "The received symbols use one machine word each. The same errors-only decoder \
    handles both fillings of the erased positions, with a separate output buffer. If twice \
    the error budget plus the erasure count is less than distance, the wrapper returns the \
    transmitted codeword in at most 51 times the supplied decoder's instruction bound."
